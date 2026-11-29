module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxRestrictionGeodesic
public import EVIPaper.Found.E.HopfLaxGeodesicMonge
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Found.R.LMSCurvature
import Mathlib.Tactic

/-! codex. The mass correction in LMS sufficiency: the recession slope bounds the
quadratic coefficient, and the integral of the characteristic speed is the endpoint cost. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

/-- After subtracting the linear term in the LMS criterion the recession slope is nonnegative. -/
theorem half_lms_le_slopeInf {d : ℕ} (hd : 1 ≤ d) {lam : ℝ} {F : ℝ → ℝ}
    (h : Sec2.LMSCondition d lam F) : ((lam / 2 : ℝ) : EReal) ≤ Sec2.slopeInf F := by
  let G := fun c ↦ F c - lam/2*c
  have hn : ConvexOn ℝ Sec2.positiveQuadrant (Sec2.Nfun d 0 G) := by
    apply h.1.congr
    rintro ⟨ρ, γ⟩ ⟨hρ, hγ⟩
    change 0 < ρ at hρ
    change 0 < γ at hγ
    have hid : (ρ/γ)^d * (γ^(d+2) / ρ^d) = γ^2 := by
      rw [div_pow, pow_add]
      field_simp
    simp only [Sec2.Nfun, G, zero_div, zero_mul, sub_zero, mul_sub]
    linarith only [congrArg (fun z : ℝ ↦ lam/2*z) hid]
  have hslope := Sec2.LMSCurvature.slopeInf_nonneg hd hn
  rw [show Sec2.slopeInf G = _ from LSC.slopeInf_sub_linear F (lam / 2)] at hslope
  exact (EReal.sub_nonneg (Or.inr (EReal.coe_ne_top _)) (Or.inr (EReal.coe_ne_bot _))).mp hslope

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At the interior source the chord of squared radii exceeds one by the local
quadratic speed times the time factor. -/
theorem hopfLaxCharacteristicGrowth_chord (s : ℝ) (u : V → EReal) (x : V) :
    (1-s) * hopfLaxCharacteristicGrowth s 0 u x ^ 2 + s * hopfLaxCharacteristicGrowth s 1 u x ^ 2 =
      1 + s*(1-s)*(4*(forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2) := by
  simp only [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, hopfLaxCharFactor]
  ring

variable [MeasurableSpace V] [BorelSpace V] {γ : ℝ → HKMeasure V} {f g : V → EReal} {s : ℝ}

namespace LogEntropyTransport.IsTightOptimalDualPair

/-- Change of variables for integrable real endpoint observables along a given geodesic. -/
theorem integral_characteristic_growth
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (hs : 0 < s) (hs' : s < 1) {t : ℝ} (ht : t ∈ Icc 0 1)
    {A : V → ℝ} (hA : Integrable A (γ t).toFiniteMeasure.toMeasure) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    let B := fun x ↦ hopfLaxCharacteristicGrowth s t u x ^ 2 * A (hopfLaxCharacteristicMap s t u x)
    Integrable B (γ s).toFiniteMeasure.toMeasure ∧
      ∫ x, B x ∂(γ s).toFiniteMeasure.toMeasure = ∫ y, A y ∂(γ t).toFiniteMeasure.toMeasure := by
  intro u B
  have hu (x : V) := half_floor_le_dualSourcePotential_one (f x)
  have hp := (h.characteristic_monge hγ hs hs' ht).weightedImage
  rw [← hp] at hA
  have hh := integral_transportGrowthMeasure
    (measurable_hopfLaxCharacteristicMap hs hs' hu t).aemeasurable
    (measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' hu t).aemeasurable hA
  rw [hp] at hh
  have hq (x : V) : ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ) =
      hopfLaxCharacteristicGrowth s t u x := Real.coe_toNNReal _ (hopfLaxCharGrowth_nonneg ..)
  change Integrable (fun x ↦ ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ)^2 *
    A (hopfLaxCharacteristicMap s t u x)) _ ∧ _ = ∫ x,
    ((hopfLaxCharacteristicGrowth s t u x).toNNReal : ℝ)^2 * A (hopfLaxCharacteristicMap s t u x)
    ∂(γ s).toFiniteMeasure.toMeasure at hh
  simp only [hq] at hh
  exact ⟨hh.1, hh.2.symm⟩

/-- The characteristic speed of the actual geodesic integrates to its squared HK distance. -/
theorem integral_characteristic_speed
    (h : IsTightOptimalDualPair (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure 1 f g)
    (hγ : Sec2.IsGeodesic γ) (hs : 0 < s) (hs' : s < 1) :
    let u := fun x ↦ dualSourcePotential 1 (f x)
    (∫ x, (4*(forwardHopfLax s u x).toReal ^ 2 + ‖hopfLaxContactGradient s u x‖ ^ 2)
      ∂(γ s).toFiniteMeasure.toMeasure) = dist (γ 0) (γ 1) ^ 2 := by
  intro u
  let v := fun x ↦ dualTargetPotential 1 (g x)
  have hu (x : V) := half_floor_le_dualSourcePotential_one (f x)
  have huv : v ≤ forwardHopfLax 1 u :=
    ((log_tight_iff_hopfLax_tight f g).mp ⟨h.target_tight, h.source_tight⟩).1.le
  have heq (t : ℝ) (ht : t ∈ Icc 0 1) : hopfLaxRestrictionMeasure hs hs' hu (γ s) t = γ t := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    exact (h.characteristic_monge hγ hs hs' ht).weightedImage
  have henergy := (hopfLaxRestriction_isGeodesic hs hs' hu
    (lowerSemicontinuous_dualSourcePotential_one h.semicontinuous.1)
    (upperSemicontinuous_dualTargetPotential_one h.semicontinuous.2) huv (γ s)
    (h.ae_mem_hopfLaxContactSet hγ ⟨hs.le, hs'.le⟩)).2
  rw [heq 0 (left_mem_Icc.mpr zero_le_one), heq 1 (right_mem_Icc.mpr zero_le_one)] at henergy
  exact henergy.symm

end LogEntropyTransport.IsTightOptimalDualPair
end EVIPaper
