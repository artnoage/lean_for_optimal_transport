/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec8.PowerEnergy
import EVIPaper.Inst.Sec4.NegativePowerEnergy
import EVIPaper.Inst.Sec4.InternalEnergy

/-! codex. Check the positive and negative power SHK constants on the probability interval. -/

namespace LMSApplicationsChecks

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec4 EVIPaper.Sec8 MeasureTheory Set
open scoped ENNReal

abbrev Interval := Icc (0 : ℝ) 1
noncomputable def ref : Measure Interval := (volume : Measure ℝ).comap Subtype.val
local instance : CompleteSpace Interval := isClosed_Icc.completeSpace_coe
local instance : Nonempty Interval := ⟨⟨0, by simp⟩⟩
local instance : IsProbabilityMeasure ref := ⟨by
  rw [ref, comap_subtype_coe_apply measurableSet_Icc, image_univ, Subtype.range_coe, Real.volume_Icc]
  norm_num⟩

noncomputable def uniform : SHKMeasure Interval := ⟨⟨ref, inferInstance⟩⟩
private def weight (_ : Unit) : ℝ := 1
private def exponent (_ : Unit) : ℝ := 2
private theorem hweight (i : Unit) : 0 ≤ weight i := by norm_num [weight]
private theorem hexponent (i : Unit) : 1 ≤ exponent i := by norm_num [exponent]
private theorem active : ∃ i, 0 < weight i ∧ 1 < exponent i := ⟨(), by norm_num [weight, exponent]⟩

noncomputable def energy (ν : SHKMeasure Interval) : EReal :=
  powerRelaxedEnergy ref hweight hexponent ν.toHKMeasure

private theorem uniform_energy : energy uniform = 1 := by
  have hsing : singularMass ref uniform.toHKMeasure = 0 :=
    (singularMass_zero_iff_ac ref _).2 Measure.AbsolutelyContinuous.rfl
  have hmoment : powerMoment ref (weight ()) (exponent ()) uniform.toHKMeasure = 1 := by
    unfold powerMoment
    calc
      _ = ∫⁻ _ : Interval, (1 : ℝ≥0∞) ∂ref := by
        apply lintegral_congr_ae
        filter_upwards [Measure.rnDeriv_self ref] with x hx
        change ENNReal.ofReal (1 * (ref.rnDeriv ref x).toReal ^ (2 : ℝ)) = 1
        simp [hx]
      _ = _ := by simp
  simpa [energy, powerRelaxedEnergy_eq ref hweight hexponent active, hsing] using
    congrArg (fun a : ℝ≥0∞ ↦ (a : EReal)) hmoment

/-- The two printed constants specialize to four and minus sixteen for P=2 and c=1. -/
theorem square_on_interval :
    PowerSphere SHKMeasure.sphere (powerRelaxedEnergy ref hweight hexponent) 2 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, energy ((fun _ : ℝ ↦ uniform) t) ≤ 4) ∧
        IsLamConvexAlong energy (-16) (fun _ : ℝ ↦ uniform) := by
  have hd : 1 ≤ Module.finrank ℝ ℝ := by simp
  have hP (i : Unit) : exponent i ≤ 2 := le_rfl
  have hΓ := isGeodesic_const uniform
  refine ⟨powerSphere_subdomain (volume : Measure ℝ) (Ω := Interval) isClosed_Icc hd hweight hexponent active hP, ?_⟩
  have hs := tr_powers_subdomain (volume : Measure ℝ) (Ω := Interval) isClosed_Icc hd hweight hexponent active hP
    (c := 1) hΓ uniform_energy.le uniform_energy.le
  norm_num [energy] at hs ⊢
  exact hs

#print axioms square_on_interval

private theorem half_range : QRange (Module.finrank ℝ ℝ) (1 / 2) := by
  left
  norm_num

/-- The uniform probability has square-root energy -1. Its level is preserved and
the exact endpoint rate is 1 along the constant geodesic. -/
theorem negative_root_on_interval :
    let e := fun ν : SHKMeasure Interval ↦ negPowerEnergy ref (1 / 2) ν.toHKMeasure
    e uniform = -1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, e ((fun _ : ℝ ↦ uniform) t) ≤ -1) ∧
      IsLamConvexAlong (fun ν ↦ (e ν : EReal)) 1 (fun _ : ℝ ↦ uniform) := by
  intro e
  let _ : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Interval → ℝ)) :=
    (inferInstance : IsFiniteMeasure ref)
  have hu : e uniform = -1 := by
    change -(∫ x, (ref.rnDeriv ref x).toReal ^ (1 / 2 : ℝ) ∂ref) = -1
    have hi : (∫ x, (ref.rnDeriv ref x).toReal ^ (1 / 2 : ℝ) ∂ref) =
        ∫ _x : Interval, (1 : ℝ) ∂ref := by
      apply integral_congr_ae
      filter_upwards [Measure.rnDeriv_self ref] with x hx
      simp [hx]
    rw [hi]
    simp
  have h := tr_negpowers_sublevel_on_measures (volume : Measure ℝ) (Ω := Interval)
    isClosed_Icc half_range (c := 1) zero_lt_one (isGeodesic_const uniform) hu.le hu.le
  rw [show 2 * (1 / 2 : ℝ) * 1 = 1 by norm_num] at h
  exact ⟨hu, h.1, h.2.1⟩

#print axioms negative_root_on_interval

private theorem posDim : 0 < Module.finrank ℝ ℝ := by simp
private theorem posScale : ∀ᵐ b ∂Measure.dirac (1 : ℝ), 0 < b := by simp

theorem bernstein_negative_drift (Ω : Set ℝ) (hΩ : IsClosed Ω) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet (volume : Measure ℝ)
    let ref := (volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)
    let F := bernstein (Module.finrank ℝ ℝ) (-3) (Measure.dirac 1)
    let hF := isEnergyDensity_bernstein posDim.ne' posScale (-3)
    let hzero := (slopeZero_bernstein posDim.ne' posScale (-3)).trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ 4 ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet (volume : Measure ℝ)
  have h := ex_bernstein_relaxedEnergy (volume : Measure ℝ) hΩ posDim (Measure.dirac 1) posScale (-3)
  norm_num [Measure.real] at h ⊢
  exact h

#print axioms bernstein_negative_drift

theorem bernstein_positive_drift (Ω : Set ℝ) (hΩ : IsClosed Ω) :
    letI := hΩ.completeSpace_coe
    letI := sigmaFinite_subdomainReference hΩ.measurableSet (volume : Measure ℝ)
    let ref := (volume : Measure ℝ).comap (Subtype.val : Ω → ℝ)
    let F := bernstein (Module.finrank ℝ ℝ) (2) (Measure.dirac 1)
    let hF := isEnergyDensity_bernstein posDim.ne' posScale (2)
    let hzero := (slopeZero_bernstein posDim.ne' posScale (2)).trans_ne (EReal.coe_ne_bot _)
    let φ := fun μ : HKMeasure Ω ↦ relaxedEnergy F hF ref μ
      (energyNegative_ne_top_of_slopeZero_ne_bot F hF.map_zero ref μ hzero)
    StronglyGeodesicallyConvex φ (-6) ∧
      StronglyGeodesicallyConvex (fun ν : SHKMeasure Ω ↦ φ ν.toHKMeasure) (-2) := by
  let _ := hΩ.completeSpace_coe
  let _ := sigmaFinite_subdomainReference hΩ.measurableSet (volume : Measure ℝ)
  have h := ex_bernstein_relaxedEnergy (volume : Measure ℝ) hΩ posDim (Measure.dirac 1) posScale (2)
  norm_num [Measure.real] at h ⊢
  exact h

#print axioms bernstein_positive_drift

end LMSApplicationsChecks
