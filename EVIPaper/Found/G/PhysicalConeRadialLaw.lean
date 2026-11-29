module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Cone
public import EVIPaper.Found.G.PhysicalChordGeometry
import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Author: codex. Squared radius of a supplied physical-cone geodesic at every angle. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Sec2
open scoped Topology

variable {X : Type*} [MetricSpace X] {γ : ℝ → PhysicalCone X}

/-- Every geodesic in the physical cone satisfies the radial quadratic identity.
The base can be empty and the endpoints and intermediate points can be the apex. -/
theorem radius_sq_on_segment (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    radius (γ t) ^ 2 = (1 - t) * radius (γ 0) ^ 2 + t * radius (γ 1) ^ 2 -
      t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  rcases isEmpty_or_nonempty X with hempty | ⟨⟨o⟩⟩
  · have hapex (p : PhysicalCone X) : p = apex := by
      rcases p with ⟨u | ⟨x, _⟩⟩
      · rfl
      · exact isEmptyElim x
    simp [hapex (γ t), hapex (γ 0), hapex (γ 1), radius, apex]
  · let x (s : ℝ) := baseWithDefault o (γ s)
    exact planar_radius_law (radius_nonneg _) (radius_nonneg _) (radius_nonneg _) ht.1 ht.2
      (min_le_right _ _) (min_le_right _ _) (le_min dist_nonneg Real.pi_pos.le)
      (truncated_angle_triangle (x 0) (x t) (x 1))
      (by rw [← hγ.dist_zero_left ht]; exact dist_sq_baseWithDefault o _ _)
      (by rw [← hγ.dist_one_right ht]; exact dist_sq_baseWithDefault o _ _)
      (dist_sq_baseWithDefault o _ _)

private theorem quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ a + (b - a - c) * u + c * u ^ 2)
      (b - a - c + (2 * c) * t) t := by
  convert! (((hasDerivAt_const t a).add ((hasDerivAt_id t).const_mul (b - a - c))).add
    (((hasDerivAt_id t).pow 2).const_mul c)) using 1
  simp only [id_eq]
  ring

private theorem slope_deriv (a b c t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ b - a - c + (2 * c) * u) (2 * c) t := by
  simpa using ((hasDerivAt_id t).const_mul (2 * c)).const_add (b - a - c)

/-- The first derivative relative to the interval is affine in time. -/
theorem has_derivWithin_radius_sq (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (fun u ↦ radius (γ u) ^ 2)
      (radius (γ 1) ^ 2 - radius (γ 0) ^ 2 - dist (γ 0) (γ 1) ^ 2 +
        (2 * dist (γ 0) (γ 1) ^ 2) * t) (Icc 0 1) t := by
  apply (quadratic_deriv _ _ _ t).hasDerivWithinAt.congr_of_mem _ ht
  intro u hu
  rw [radius_sq_on_segment hγ hu]
  ring

/-- The second derivative relative to the closed interval includes both endpoints. -/
theorem has_second_derivWithin_radius_sq (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    HasDerivWithinAt (derivWithin (fun u ↦ radius (γ u) ^ 2) (Icc 0 1))
      (2 * dist (γ 0) (γ 1) ^ 2) (Icc 0 1) t := by
  apply (slope_deriv (radius (γ 0) ^ 2) (radius (γ 1) ^ 2) _ t).hasDerivWithinAt.congr_of_mem _ ht
  exact fun u hu ↦ (has_derivWithin_radius_sq hγ hu).derivWithin (uniqueDiffOn_Icc zero_lt_one u hu)

/-- At every interior time this is also the ordinary two-sided second derivative. -/
theorem has_second_deriv_radius_sq (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (deriv (fun u ↦ radius (γ u) ^ 2)) (2 * dist (γ 0) (γ 1) ^ 2) t := by
  apply ((has_second_derivWithin_radius_sq hγ (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with u hu
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds hu.1 hu.2)).symm

end EVIPaper.PhysicalCone
