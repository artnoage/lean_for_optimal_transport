/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.Scaling
import EVIPaper.Found.E.Separation
import EVIPaper.Found.G.Geodesic

/-!
# R6 §3(d). Rigidity of geodesics issuing from the zero measure

Author: codex

The distance is the concrete cone-plan infimum for finite Borel measures.
Two-radius scaling and separation suffice to identify every intermediate measure.
-/

namespace Codex.LMS23.ZeroEndpoint

open EVIPaper EVIPaper.Sec2 Set
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The two radial distance identities determine the entire measure. -/
theorem point_of_radial_distances (ν μ : HKMeasure X) (t : ℝ≥0)
    (h₀ : hkDistance ⟨0⟩ ν = (t : ℝ) * hkDistance ⟨0⟩ μ)
    (h₁ : hkDistance ν μ ^ 2 = (1 - (t : ℝ)) ^ 2 * hkDistance ⟨0⟩ μ ^ 2) :
    ν = μ.scaleRadius t := by
  have h := hkDistance_sq_scaleRadius ν μ 1 t
  rw [HKMeasure.scaleRadius_one, ← hkDistance_zero_left_sq ν, ← hkDistance_zero_left_sq μ,
    h₀, h₁] at h
  apply (hkDistance_eq_zero_iff _ _).mp
  apply (sq_eq_zero_iff).mp
  calc
    _ = _ := h
    _ = 0 := by push_cast; ring

/-- Equality in the mass lower bound implies proportionality whenever the reference is nonzero. -/
theorem saturation_is_proportional (ν μ : HKMeasure X) (hμ : 0 < hkDistance ⟨0⟩ μ)
    (h : hkDistance ν μ = |hkDistance ⟨0⟩ ν - hkDistance ⟨0⟩ μ|) :
    ν = μ.scaleRadius (hkDistance ⟨0⟩ ν / hkDistance ⟨0⟩ μ).toNNReal := by
  let t := (hkDistance ⟨0⟩ ν / hkDistance ⟨0⟩ μ).toNNReal
  have ht : (t : ℝ) * hkDistance ⟨0⟩ μ = hkDistance ⟨0⟩ ν := by
    dsimp only [t]
    rw [Real.coe_toNNReal _ (div_nonneg (hkDistance_nonneg ⟨0⟩ ν) hμ.le), div_mul_cancel₀ _ hμ.ne']
  apply point_of_radial_distances ν μ t ht.symm
  rw [h, sq_abs, ← mul_pow]
  have hdiff : (1 - (t : ℝ)) * hkDistance ⟨0⟩ μ = hkDistance ⟨0⟩ μ - hkDistance ⟨0⟩ ν := by
    linarith only [ht]
  rw [hdiff]
  ring

variable [CompleteSpace X]

/-- Radius scaling multiplies the underlying measure by t² on the unit interval. -/
noncomputable def ray (μ : HKMeasure X) (t : ℝ) : HKMeasure X := μ.scaleRadius t.toNNReal

theorem ray_geodesic (μ : HKMeasure X) : IsGeodesicBetween (ray μ) ⟨0⟩ μ := by
  have h₀ : ray μ 0 = ⟨0⟩ := by simp [ray]
  have h₁ : ray μ 1 = μ := by simp [ray]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h₀, h₁⟩
  rw [h₀, h₁, HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance, hkDistance_zero_left]
  change hkDistance (μ.scaleRadius s.toNNReal) (μ.scaleRadius t.toNNReal) = _
  rw [hkDistance_scaleRadius_same, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ ht.1,
    abs_sub_comm s t]

/-- Every constant-speed HK geodesic from zero agrees with the explicit ray on [0,1]. -/
theorem unique_geodesic_from_zero (μ : HKMeasure X) {γ : ℝ → HKMeasure X}
    (hg : IsGeodesicBetween γ ⟨0⟩ μ) : EqOn γ (ray μ) (Icc 0 1) := by
  intro t ht
  have h₀ := hg.1.dist_zero_left ht
  have h₁ := hg.1.dist_sq ht one_mem_unit
  rw [hg.2.1, hg.2.2] at h₀ h₁
  apply point_of_radial_distances (γ t) μ t.toNNReal
  · simpa only [Real.coe_toNNReal t ht.1, HKMeasure.dist_eq_hkDistance] using h₀
  · simpa only [Real.coe_toNNReal t ht.1, HKMeasure.dist_eq_hkDistance] using h₁

/-- Reversing time gives the corresponding uniqueness statement for destruction. -/
theorem unique_geodesic_to_zero (μ : HKMeasure X) {γ : ℝ → HKMeasure X}
    (hg : IsGeodesicBetween γ μ ⟨0⟩) : EqOn γ (fun t ↦ ray μ (1 - t)) (Icc 0 1) := by
  intro t ht
  have h := unique_geodesic_from_zero μ hg.reverse (one_sub_mem_unit ht)
  simpa only [sub_sub_cancel] using h

#print axioms point_of_radial_distances
#print axioms saturation_is_proportional
#print axioms ray_geodesic
#print axioms unique_geodesic_from_zero
#print axioms unique_geodesic_to_zero

end Codex.LMS23.ZeroEndpoint
