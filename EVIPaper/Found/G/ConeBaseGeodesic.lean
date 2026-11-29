module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordRay
public import EVIPaper.Found.G.ConeAngularProjection

/-! # Projecting geodesics between unit points of a metric cone

For a base angle strictly below π the planar chord stays away from the apex. At its
angular parametrization the base distance is exactly the difference of the two angles.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2.MetricCone

open Set Real EVIPaper.Sec3

variable {P C : Type*} [MetricSpace P] [PseudoMetricSpace C] (K : MetricCone P C)

private theorem unit_chord_ends {L : ℝ} (hL : 0 < L) (hπ : L < π) :
    UnitChord.parameter L 0 = 0 ∧ UnitChord.parameter L 1 = 1 := by
  have h₀ := UnitChord.parameter_div_radius hL hπ (left_mem_Icc.mpr zero_le_one)
  have h₁ := UnitChord.one_sub_parameter_div_radius hL hπ (right_mem_Icc.mpr zero_le_one)
  rw [zero_mul, sin_zero, zero_div, div_eq_zero_iff] at h₀
  rw [sub_self, zero_mul, sin_zero, zero_div, div_eq_zero_iff] at h₁
  exact ⟨h₀.resolve_right (UnitChord.radius_pos hL.le hπ (left_mem_Icc.mpr zero_le_one)).ne',
    (sub_eq_zero.mp <| h₁.resolve_right
      (UnitChord.radius_pos hL.le hπ (right_mem_Icc.mpr zero_le_one)).ne').symm⟩

/-- Every cone geodesic between distinct unit endpoints below the antipodal angle projects
to a base geodesic. At angular time t the cone point is recovered with its exact radius. -/
theorem project_unit_geodesic {p q : P} {γ : ℝ → C}
    (hγ : IsGeodesicBetween γ (K.scale 1 p) (K.scale 1 q))
    (hL : 0 < dist p q) (hπ : dist p q < π) :
    ∃ σ : ℝ → P, IsGeodesicBetween σ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      K.scale (UnitChord.radius (dist p q) t) (σ t) = γ (UnitChord.parameter (dist p q) t) := by
  obtain ⟨h₀, h₁⟩ := unit_chord_ends hL hπ
  exact K.project_chord_by_angle zero_le_one zero_le_one hγ h₀ h₁ fun t ht ↦
    ⟨UnitChord.parameter_mem hL hπ ht, UnitChord.radius_pos hL.le hπ ht,
      UnitChord.seg_parameter_eq_polar hL hπ ht⟩

include K

/-- Geodesicity of the cone gives geodesics between all base pairs below angle π. -/
theorem base_geodesicSpace_of_lt_pi [GeodesicSpace C] (hπ : ∀ p q : P, dist p q < π) :
    GeodesicSpace P := by
  refine ⟨fun p q ↦ ?_⟩
  rcases eq_or_ne p q with rfl | h
  · exact ⟨fun _ ↦ p, isGeodesic_const p, rfl, rfl⟩
  obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic (K.scale 1 p) (K.scale 1 q)
  obtain ⟨σ, hσ, _⟩ := K.project_unit_geodesic hγ (dist_pos.mpr h) (hπ p q)
  exact ⟨σ, hσ⟩

end EVIPaper.Sec2.MetricCone
