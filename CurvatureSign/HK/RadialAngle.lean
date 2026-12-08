module

public import CurvatureSign.HK.RadialVariation
public import EVIPaper.Found.E.HKLocalAngles

/-!
# The local angle inequality for the HK radial correction

Apply the local angle condition at the node to the observer and to the
outward radial chord. At the zero measure both incoming derivatives are
nonnegative.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [CompleteSpace X]

/-- At every node satisfying LAC the spatial angle constant for an observer
is its distance from the node plus its radial correction coefficient. -/
theorem radialCorrection_angle {x w y z : HKMeasure X} {ξ ζ η : ℝ → HKMeasure X}
    (D : ℝ) (hlac : LAC x) (hξ : IsGeodesicBetween ξ x y) (hζ : IsGeodesicBetween ζ x z)
    (hη : IsGeodesicBetween η x w) :
    -((dist x w + massRadius w.toFiniteMeasure / cos D^2)*sqrt (DeltaSq ξ ζ)) ≤
      upProd ξ η + upProd ζ η + chordRightDeriv (radialCorrection D w) ξ +
        chordRightDeriv (radialCorrection D w) ζ := by
  let K := massRadius w.toFiniteMeasure / cos D^2
  have hK : 0 ≤ K := div_nonneg (massRadius_nonneg _) (sq_nonneg _)
  let r := massRadius x.toFiniteMeasure
  let δ := sqrt (DeltaSq ξ ζ)
  have hδ : 0 ≤ δ := sqrt_nonneg _
  have obs := cp_CS hlac hξ.1 hζ.1 hη.1 hξ.2.1 hζ.2.1 hη.2.1
  rw [hη.2.1, hη.2.2] at obs
  change -(dist x w * δ) ≤ _ at obs
  change -((dist x w + K)*δ) ≤ _
  suffices -(K*δ) ≤ chordRightDeriv (radialCorrection D w) ξ + chordRightDeriv (radialCorrection D w) ζ by
    linarith only [obs, this]
  rcases (massRadius_nonneg x.toFiniteMeasure).eq_or_lt with hz | hr
  · have H {γ : ℝ → HKMeasure X} (hg : IsGeodesic γ) (h₀ : γ 0 = x) :
        0 ≤ chordRightDeriv (radialCorrection D w) γ := by
      have hd := massRadius_hasDerivWithinAt_zero hg (by rw [h₀, ← hz])
      change 0 ≤ derivWithin (fun t ↦ K*massRadius (γ t).toFiniteMeasure) (Ioi 0) 0
      rw [(hd.const_mul K).derivWithin (uniqueDiffWithinAt_Ioi 0)]
      exact mul_nonneg hK dist_nonneg
    linarith only [H hξ.1 hξ.2.1, H hζ.1 hζ.2.1, mul_nonneg hK hδ]
  · have H {γ : ℝ → HKMeasure X} (hg : IsGeodesic γ) (h₀ : γ 0 = x) :
        chordRightDeriv (radialCorrection D w) γ = (K/r)*upProd γ (outwardRadial x) := by
      have hd := massRadius_hasDerivWithinAt_pos hg (h₀ ▸ hr)
      change derivWithin (fun t ↦ K*massRadius (γ t).toFiniteMeasure) (Ioi 0) 0 = _
      rw [(hd.const_mul K).derivWithin (uniqueDiffWithinAt_Ioi 0), h₀]
      dsimp only [r]
      ring
    have Hrad := cp_CS hlac hξ.1 hζ.1 (outwardRadial_geodesic x) hξ.2.1 hζ.2.1 (outwardRadial_zero x)
    rw [outwardRadial_speed] at Hrad
    change -(r*δ) ≤ _ at Hrad
    rw [H hξ.1 hξ.2.1, H hζ.1 hζ.2.1, ← mul_add]
    have eq : -(K*δ) = (K/r) * (-(r*δ)) := by
      field_simp [show r ≠ 0 from hr.ne']
    rw [eq]
    exact mul_le_mul_of_nonneg_left Hrad (div_nonneg hK hr.le)

/-- The angle inequality in Proposition p:hk on every closed Euclidean
subdomain, for all triples of ordinary arms, including at the apex. -/
theorem subdomain_radial_angle {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Ω : Set E} [hΩ : IsClosed Ω]
    {x w y z : HKMeasure Ω} {ξ ζ η : ℝ → HKMeasure Ω} (D : ℝ)
    (hξ : IsGeodesicBetween ξ x y) (hζ : IsGeodesicBetween ζ x z) (hη : IsGeodesicBetween η x w) :
    -((dist x w + massRadius w.toFiniteMeasure / cos D^2)*sqrt (DeltaSq ξ ζ)) ≤
      upProd ξ η + upProd ζ η + chordRightDeriv (radialCorrection D w) ξ +
        chordRightDeriv (radialCorrection D w) ζ :=
  radialCorrection_angle D (lac_hk_subdomain hΩ.measurableSet x) hξ hζ hη

end CurvatureSign.HK

