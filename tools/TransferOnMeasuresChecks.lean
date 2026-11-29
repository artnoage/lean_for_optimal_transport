/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.Transfer
import EVIPaper.Inst.Sec3.RadialEnergy

/-! Author: codex. Appendix A audit of the transfer theorem on the actual HK and SHK metrics. -/

namespace AppendixTransferReview

open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 Set Filter Topology

/-- Manuscript Theorem 3.2, with its ordinary right limit (possibly minus infinity),
actual squared-radius multiplication of measures, and the printed real convexity conclusion. -/
theorem transfer_on_measures {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X]
    {φ : HKMeasure X → EReal} {Λ C : ℝ} (hlsc : LowerSemicontinuous φ)
    (hbot : NeverBot φ) (hconv : StronglyGeodesicallyConvex φ Λ)
    {ν : ℝ → SHKMeasure X} (hν : IsGeodesic ν)
    (hfin : ∀ t ∈ Icc (0 : ℝ) 1, φ (ν t).toHKMeasure < ⊤)
    (hr : ∀ t ∈ Icc (0 : ℝ) 1, ∃ D : EReal, D ≤ (C : EReal) ∧
      Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : EReal) *
        (φ ⟨((1 + h) ^ 2).toNNReal • (ν t).toHKMeasure.toFiniteMeasure⟩ -
          φ (ν t).toHKMeasure)) (𝓝[>] 0) (𝓝 D)) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦
      (φ (ν t).toHKMeasure).toReal - (Λ - C) / 2 * dist (ν 0) (ν 1) ^ 2 * t ^ 2) := by
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      rightDerivAtOne (fun r : ℝ ↦ φ (HKMeasure.hkSpace.scale r (ν t).toHKMeasure)) ≤
        (C : EReal) := by
    intro t ht
    obtain ⟨D, hle, hlim⟩ := hr t ht
    have hq : Tendsto
        (radialQuot (fun r : ℝ ↦ φ (HKMeasure.hkSpace.scale r (ν t).toHKMeasure)))
        (𝓝[>] 0) (𝓝 D) := by
      change Tendsto (fun h : ℝ ↦ ((h⁻¹ : ℝ) : EReal) *
        (φ (HKMeasure.hkSpace.scale (1 + h) (ν t).toHKMeasure) -
          φ (HKMeasure.hkSpace.scale 1 (ν t).toHKMeasure))) (𝓝[>] 0) (𝓝 D)
      rw [(HKMeasure.hkSpace (X := X)).scale_one]
      exact hlim
    exact hq.liminf_eq.le.trans hle
  have H := tr_T1_HK (SHKMeasure.sphere (X := X)) hlsc hbot hconv hν hfin hD
  exact H.convexOn hfin (fun t _ ↦ hbot (ν t).toHKMeasure)

#print axioms transfer_on_measures

section SupportingStatements

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]

/-- The total mass of the measure over the planar point z is |z|² as in (3.7). -/
theorem sector_mass (ν : ℝ → SHKMeasure X) (z : ℂ) :
    (((sectorMap SHKMeasure.metricCone ν z).toFiniteMeasure : Measure X) univ).toReal =
      ‖z‖ ^ 2 := by
  rw [← SHKMeasure.radius_sq, radius_sectorMap]

variable {E : ℝ → ℝ} (hE : IsEnergyDensity E) (m : Measure X) [SigmaFinite m]
  {L : ℝ} (hL : slopeInf E ≤ (L : EReal)) (hn : ∀ μ : HKMeasure X, energyNegative E m μ ≠ ⊤)

include hL

/-- The liminf of the radial quotients is at most 2L at every probability.
Finite recession gives finiteness at the unit point, including for negative L. -/
theorem relaxed_energy_radial_bound (ν : SHKMeasure X) :
    radialDeriv SHKMeasure.metricCone (fun μ ↦ relaxedEnergy E hE m μ (hn μ)) ν ≤
      ((2 * L : ℝ) : EReal) := by
  apply (radialGrowthBound_relaxedEnergy hE m hL hn).radialDeriv_le
    (fun μ ↦ relaxedEnergy_ne_bot E hE m μ (hn μ))
  exact (relaxedEnergy_mass_upper hE m _ hL (hn _)).trans_lt (EReal.coe_lt_top _)

/-- With the remaining lower semicontinuity input, Corollary 3.6 applies to
the actual relaxed energy under its printed strong HK convexity hypothesis. -/
theorem relaxed_energy_transfer_of_lsc {Λ : ℝ}
    (hlsc : LowerSemicontinuous (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ (hn μ)))
    (hconv : StronglyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE m μ (hn μ)) Λ) :
    StronglyGeodesicallyConvex
      (fun ν : SHKMeasure X ↦ relaxedEnergy E hE m ν.toHKMeasure (hn ν.toHKMeasure))
      (Λ - 2 * L) := by
  have H := tr_global_of_baseDiam SHKMeasure.metricCone SHKMeasure.sphere.baseDiamLeHalfPi
    hlsc (fun μ ↦ relaxedEnergy_ne_bot E hE m μ (hn μ)) hconv
    (radialGrowthBound_relaxedEnergy hE m hL hn)
  simpa only [SHKMeasure.metricCone_scale, one_pow, Real.toNNReal_one, one_smul] using H

#print axioms sector_mass
#print axioms relaxed_energy_radial_bound
#print axioms relaxed_energy_transfer_of_lsc

end SupportingStatements

end AppendixTransferReview
