module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Inst.Sec2.HKMeasure
public import EVIPaper.Sec3.Recession

/-! Author: codex. The Section 3 radial energy bound on the concrete HK cone. -/

@[expose] public section

namespace EVIPaper.Sec3

open MeasureTheory Set
open scoped NNReal ENNReal

open Filter Topology Sec2 in
/-- Theorem 3.2 (`tr:T1`). On a given SHK geodesic, a uniform upper bound on the
ordinary right radial derivative of a strongly HK-convex energy gives the printed
real convexity inequality. The derivative may equal minus infinity. — codex -/
theorem tr_T1_measures {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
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

/-- A finite upper recession bound controls energy on every probability ray whenever
the negative part is finite on all finite measures. The two Section 2 domain
hypotheses each supply that guard. -/
theorem radialGrowthBound_relaxedEnergy {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] [Nonempty X]
    {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (reference : Measure X) [SigmaFinite reference]
    {L : ℝ} (hL : Sec2.slopeInf E ≤ (L : EReal))
    (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤) :
    RadialGrowthBound SHKMeasure.metricCone (fun μ ↦ relaxedEnergy E hE reference μ (hneg μ)) L := by
  intro ν s r hs hsr
  have hab := Real.toNNReal_mono (pow_le_pow_left₀ hs.le hsr 2)
  have hm : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 :=
    (SHKMeasure.equivMassOne ν).2
  have h := relaxedEnergy_smul_le hE reference ν.toHKMeasure hab hL (hneg _) (hneg _)
  simpa only [SHKMeasure.metricCone_scale, Real.coe_toNNReal _ (sq_nonneg _), hm, mul_one] using h

end EVIPaper.Sec3

namespace EVIPaper.Sec3

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X] (reference : Measure X)
  {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) {Λ : ℝ}

/-- The concrete transfer at the exact finite recession slope. A probability endpoint
supplies nonemptiness of the base whenever a geodesic is under consideration. -/
private theorem tr_global_relaxedEnergy [SigmaFinite reference]
    (hneg : ∀ μ : HKMeasure X, energyNegative E reference μ ≠ ⊤)
    (htop : Sec2.slopeInf E ≠ ⊤)
    (hlsc : LowerSemicontinuous (fun μ ↦ relaxedEnergy E hE reference μ (hneg μ)))
    (hconv : Sec2.StronglyGeodesicallyConvex (fun μ ↦ relaxedEnergy E hE reference μ (hneg μ)) Λ) :
    Sec2.StronglyGeodesicallyConvex
      (fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure (hneg _))
      (Λ - 2 * (Sec2.slopeInf E).toReal) := by
  intro γ hγ h₀ h₁
  have : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨γ 0⟩
  have hL := (EReal.coe_toReal htop (Sec2.bot_lt_slopeInf E).ne').ge
  have result := tr_global_of_baseDiam SHKMeasure.metricCone SHKMeasure.sphere.baseDiamLeHalfPi
    hlsc (fun μ ↦ relaxedEnergy_ne_bot E hE reference μ (hneg μ)) hconv
    (radialGrowthBound_relaxedEnergy hE reference hL hneg)
  simp only [SHKMeasure.metricCone_scale, one_pow, Real.toNNReal_one, one_smul] at result
  exact result γ hγ h₀ h₁

/-- Corollary 3.6 for a finite reference, including infinite negative initial slope. -/
theorem tr_global_relaxedEnergy_finite [IsFiniteMeasure reference] (htop : Sec2.slopeInf E ≠ ⊤)
    (hconv : Sec2.StronglyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_finite_reference hE reference μ)) Λ) :
    Sec2.StronglyGeodesicallyConvex (fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_finite_reference hE reference _)) (Λ - 2 * (Sec2.slopeInf E).toReal) :=
  tr_global_relaxedEnergy reference hE (energyNegative_ne_top_of_finite_reference hE reference)
    htop (LSC.lowerSemicontinuous_relaxedEnergy_hk_finite reference hE) hconv

/-- Corollary 3.6 for a σ-finite reference finite on closed balls and a finite initial slope. -/
theorem tr_global_relaxedEnergy_ball [SigmaFinite reference]
    (hball : ∀ (x : X) (R : ℝ), reference (Metric.closedBall x R) ≠ ⊤)
    (h₀ : Sec2.slopeZero E ≠ ⊥) (htop : Sec2.slopeInf E ≠ ⊤)
    (hconv : Sec2.StronglyGeodesicallyConvex (fun μ : HKMeasure X ↦ relaxedEnergy E hE reference μ
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference μ h₀)) Λ) :
    Sec2.StronglyGeodesicallyConvex (fun ν : SHKMeasure X ↦ relaxedEnergy E hE reference ν.toHKMeasure
      (energyNegative_ne_top_of_slopeZero_ne_bot E hE.map_zero reference _ h₀))
      (Λ - 2 * (Sec2.slopeInf E).toReal) :=
  tr_global_relaxedEnergy reference hE (fun μ ↦ energyNegative_ne_top_of_slopeZero_ne_bot
    E hE.map_zero reference μ h₀) htop
    (LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_of_slopeZero_ne_bot reference hball hE h₀).1 hconv

end EVIPaper.Sec3
