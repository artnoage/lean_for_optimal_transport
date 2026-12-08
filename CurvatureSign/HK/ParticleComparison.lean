module

public import CurvatureSign.HK.ParticleMoments
public import EVIPaper.Found.E.ConeObserverIntegration

/-!
# Integrating the three-time HK comparison

The observer is frozen at the middle time. The radial interpolation error of
each cone particle is nonnegative, so the observer-radius bound can be applied
before integration. Only second moments enter the resulting measure inequality.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.PhysicalCone

variable {L X : Type*} [MeasurableSpace L] [MeasurableSpace X] [MetricSpace X]
  [BorelSpace X] [SecondCountableTopology X]

/-- A compensated physical comparison on common labels implies the 1-semiconcavity
inequality at the same three measures, with observer correction equal to K times
the mass radius. The two endpoint–observer pairs may be arbitrary competitors. -/
theorem mass_compensation_of_particles (β : FiniteMeasure L) {A B S W : L → PhysicalCone X}
    {μa μb μs ν : HKMeasure X} {t K : ℝ} (ht : t ∈ Icc 0 1) (hK : 0 ≤ K)
    (hr : 0 < massRadius μs.toFiniteMeasure)
    (hA : Measurable A) (hB : Measurable B) (hS : Measurable S) (hW : Measurable W)
    (hma : homogeneousMarginal (β.toMeasure.map A) = μa.toFiniteMeasure.toMeasure)
    (hmb : homogeneousMarginal (β.toMeasure.map B) = μb.toFiniteMeasure.toMeasure)
    (hms : homogeneousMarginal (β.toMeasure.map S) = μs.toFiniteMeasure.toMeasure)
    (hn : homogeneousMarginal (β.toMeasure.map W) = ν.toFiniteMeasure.toMeasure)
    (hAB : conePlanCost (β.map (fun l ↦ (A l, B l))) = hkCostInf μa μb)
    (hSW : (∫ l, dist (S l) (W l)^2 ∂β.toMeasure) = hkDistance μs ν^2)
    (hbound : ∀ᵐ l ∂β.toMeasure, radius (W l) ≤ (K / massRadius μs.toFiniteMeasure)*radius (S l))
    (hconv : ∀ᵐ l ∂β.toMeasure, radius (S l) ≤ (1-t)*radius (A l) + t*radius (B l))
    (hpoint : ∀ᵐ l ∂β.toMeasure,
      (1-t)*dist (A l) (W l)^2 + t*dist (B l) (W l)^2 ≤
        dist (S l) (W l)^2 + t*(1-t)*dist (A l) (B l)^2 +
        2*radius (W l)*((1-t)*radius (A l) + t*radius (B l) - radius (S l))) :
    (1-t)*(hkDistance μa ν^2/2-K*massRadius μa.toFiniteMeasure) +
      t*(hkDistance μb ν^2/2-K*massRadius μb.toFiniteMeasure) ≤
      hkDistance μs ν^2/2-K*massRadius μs.toFiniteMeasure + t*(1-t)*hkDistance μa μb^2/2 := by
  let r := massRadius μs.toFiniteMeasure
  let E := fun l ↦ (1-t)*(radius (S l)*radius (A l)) + t*(radius (S l)*radius (B l)) - radius (S l)^2
  obtain ⟨iE, hE⟩ := radial_interpolation_moment β hA hB hS hma hmb hms ht
  change Integrable E β.toMeasure at iE
  change (∫ l, E l ∂β.toMeasure) ≤ r*((1-t)*massRadius μa.toFiniteMeasure +
    t*massRadius μb.toFiniteMeasure - r) at hE
  have point : ∀ᵐ l ∂β.toMeasure, (1-t)*dist (A l) (W l)^2 + t*dist (B l) (W l)^2 ≤
      dist (S l) (W l)^2 + t*(1-t)*dist (A l) (B l)^2 + (2*(K/r))*E l := by
    filter_upwards [hbound, hconv, hpoint] with l hR hδ hp
    have hu := mul_le_mul_of_nonneg_right hR (sub_nonneg.mpr hδ)
    dsimp only [E, r]
    linarith only [hu, hp]
  have aa := admissiblePlan_map_pair_of_homogeneousMarginals β hA hW hma hn
  have ab := admissiblePlan_map_pair_of_homogeneousMarginals β hB hW hmb hn
  have am := admissiblePlan_map_pair_of_homogeneousMarginals β hS hW hms hn
  have ae := admissiblePlan_map_pair_of_homogeneousMarginals β hA hB hma hmb
  have ia := integrable_sq_dist_of_admissible_pair β hA hW aa
  have ib := integrable_sq_dist_of_admissible_pair β hB hW ab
  have im := integrable_sq_dist_of_admissible_pair β hS hW am
  have ie := integrable_sq_dist_of_admissible_pair β hA hB ae
  have hi := integral_mono_ae ((ia.const_mul (1-t)).add (ib.const_mul t))
    ((im.add (ie.const_mul (t*(1-t)))).add (iE.const_mul (2*(K/r)))) point
  have ims : Integrable (fun l ↦ dist (S l) (W l)^2 + t*(1-t)*dist (A l) (B l)^2) β.toMeasure :=
    im.add (ie.const_mul _)
  simp only [Pi.add_apply] at hi
  rw [integral_add (ia.const_mul _) (ib.const_mul _),
    integral_add ims (iE.const_mul _), integral_add im (ie.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hSW, integral_sq_dist_eq_hkDistance_sq_of_optimal β hA hB ae hAB] at hi
  have L := add_le_add (mul_le_mul_of_nonneg_left (hkDistance_sq_le_integral_sq_dist β hA hW aa)
    (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left (hkDistance_sq_le_integral_sq_dist β hB hW ab) ht.1)
  have he := mul_le_mul_of_nonneg_left hE (show 0 ≤ 2*(K/r) by positivity)
  rw [show 2*(K/r)*(r*((1-t)*massRadius μa.toFiniteMeasure + t*massRadius μb.toFiniteMeasure-r)) =
    2*K*((1-t)*massRadius μa.toFiniteMeasure + t*massRadius μb.toFiniteMeasure-r) by
    field_simp [show r ≠ 0 from hr.ne']] at he
  change _ ≤ hkDistance μs ν^2/2-K*r + t*(1-t)*hkDistance μa μb^2/2
  linarith only [L, hi, he]

end CurvatureSign.HK

