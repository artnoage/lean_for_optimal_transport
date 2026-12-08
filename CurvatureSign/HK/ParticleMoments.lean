module

public import CurvatureSign.HK.ObserverDensity
public import EVIPaper.Found.M.RadialMoments
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Second moments of the particle radii

Cauchy–Schwarz bounds the finite interpolation remainder using only homogeneous
marginals, for any common choice of particle labels and normalization.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.HK

open Set Real MeasureTheory EVIPaper EVIPaper.PhysicalCone

variable {L X : Type*} [MeasurableSpace L] [MeasurableSpace X] (β : FiniteMeasure L)

/-- The homogeneous marginal determines the full second moment of any labeled radius. -/
theorem particle_radius_moment {A : L → PhysicalCone X} (hA : Measurable A) {μ : FiniteMeasure X}
    (hm : homogeneousMarginal (β.toMeasure.map A) = μ.toMeasure) :
    MemLp (fun l ↦ radius (A l)) 2 β.toMeasure ∧
    (∫ l, radius (A l)^2 ∂β.toMeasure) = massRadius μ^2 := by
  have hmA := (measurable_radius.comp hA).pow_const 2
  have hp := ae_of_all β.toMeasure fun l ↦ sq_nonneg (radius (A l))
  have he := homogeneousMarginal_mass (β.toMeasure.map A)
  rw [hm, lintegral_map (measurable_radius.pow_const 2).ennreal_ofReal hA] at he
  have hI := (lintegral_ofReal_ne_top_iff_integrable hmA.aestronglyMeasurable hp).mp
    (he.symm.trans_ne (measure_ne_top _ _))
  refine ⟨(memLp_two_iff_integrable_sq (measurable_radius.comp hA).aestronglyMeasurable).mpr hI, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hp hmA.aestronglyMeasurable, ← he, massRadius_sq]
  rfl

omit [MeasurableSpace X] in
private theorem radius_cauchy {A B : L → PhysicalCone X} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hA : MemLp (fun l ↦ radius (A l)) 2 β.toMeasure) (hB : MemLp (fun l ↦ radius (B l)) 2 β.toMeasure)
    (ha : (∫ l, radius (A l)^2 ∂β.toMeasure) = r^2) (hb : (∫ l, radius (B l)^2 ∂β.toMeasure) = s^2) :
    (∫ l, radius (A l)*radius (B l) ∂β.toMeasure) ≤ r*s := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (f := fun l ↦ radius (A l)) (g := fun l ↦ radius (B l))
    (ae_of_all _ fun l ↦ radius_nonneg _) (ae_of_all _ fun l ↦ radius_nonneg _)
    (by simpa using hA) (by simpa using hB)
  simpa only [Real.rpow_two, ← sqrt_eq_rpow, ha, hb, sqrt_sq hr, sqrt_sq hs] using h

/-- The expected radial interpolation error, multiplied by the contact radius of each
particle, is bounded by the interpolation error of the three mass radii. -/
theorem radial_interpolation_moment {A B S : L → PhysicalCone X} {μa μb μs : FiniteMeasure X}
    (hA : Measurable A) (hB : Measurable B) (hS : Measurable S)
    (hma : homogeneousMarginal (β.toMeasure.map A) = μa.toMeasure)
    (hmb : homogeneousMarginal (β.toMeasure.map B) = μb.toMeasure)
    (hms : homogeneousMarginal (β.toMeasure.map S) = μs.toMeasure) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let E := fun l ↦ (1-t)*(radius (S l)*radius (A l)) +
      t*(radius (S l)*radius (B l)) - radius (S l)^2
    Integrable E β.toMeasure ∧ (∫ l, E l ∂β.toMeasure) ≤ massRadius μs *
      ((1-t)*massRadius μa + t*massRadius μb - massRadius μs) := by
  intro E
  obtain ⟨iA, ha⟩ := particle_radius_moment β hA hma
  obtain ⟨iB, hb⟩ := particle_radius_moment β hB hmb
  obtain ⟨iS, hs⟩ := particle_radius_moment β hS hms
  have i₀ : Integrable (fun l ↦ (1-t)*(radius (S l)*radius (A l))) β.toMeasure :=
    (iS.integrable_mul iA).const_mul (1-t)
  have i₁ : Integrable (fun l ↦ t*(radius (S l)*radius (B l))) β.toMeasure :=
    (iS.integrable_mul iB).const_mul t
  have ip : Integrable (fun l ↦ (1-t)*(radius (S l)*radius (A l)) +
    t*(radius (S l)*radius (B l))) β.toMeasure := i₀.add i₁
  refine ⟨ip.sub iS.integrable_sq, ?_⟩
  dsimp only [E]
  rw [integral_sub ip iS.integrable_sq, integral_add i₀ i₁,
    integral_const_mul, integral_const_mul, hs]
  have h₀ := radius_cauchy β (massRadius_nonneg _) (massRadius_nonneg _) iS iA hs ha
  have h₁ := radius_cauchy β (massRadius_nonneg _) (massRadius_nonneg _) iS iB hs hb
  linarith only [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht.2), mul_le_mul_of_nonneg_left h₁ ht.1]

end CurvatureSign.HK

