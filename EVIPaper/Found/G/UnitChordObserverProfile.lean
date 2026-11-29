module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordCover
public import EVIPaper.Found.G.UnitChordRay
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! codex. The relation between the cone squared-distance profile and the cosine of the
observer distance on the base, at the exact affine parameter of the unit chord. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Sec2 Sec3 Real Set

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

theorem lift_parameter (K : MetricCone P C) {σ : ℝ → P}
    (hL : 0 < dist (σ 0) (σ 1)) (hπ : dist (σ 0) (σ 1) < π) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let L := dist (σ 0) (σ 1)
    lift K σ 1 (parameter L t) = K.scale (radius L t) (σ t) := by
  intro L
  have hθ : t * L ∈ Icc (0 : ℝ) L :=
    ⟨mul_nonneg ht.1 hL.le, mul_le_of_le_one_left hL.le ht.2⟩
  change sectorMap K σ (seg (polar 0 1) (polar L 1) (parameter L t)) = _
  rw [seg_parameter_eq_polar hL hπ ht, sectorMap_polar K rfl hπ.le (radius_pos hL.le hπ ht) hθ,
    mul_div_cancel_right₀ t hL.ne']

/-- The half-squared cone distance from the lifted geodesic to a unit observer. -/
noncomputable def coneProfile (K : MetricCone P C) (σ : ℝ → P) (w : P) (s : ℝ) :=
  1 / 2 * dist (lift K σ 1 s) (K.scale 1 w) ^ 2

theorem one_sub_cos_eq_profile (K : MetricCone P C) {σ : ℝ → P} (w : P)
    (hL : 0 < dist (σ 0) (σ 1)) (hπ : dist (σ 0) (σ 1) < π) {t : ℝ} (ht : t ∈ Icc 0 1) :
    let L := dist (σ 0) (σ 1)
    1 - cos (dist (σ t) w) = coneProfile K σ w (parameter L t) / radius L t -
      radius L t / 2 + 1 - 1 / (2 * radius L t) := by
  intro L
  have hr := radius_pos hL.le hπ ht
  unfold coneProfile
  rw [lift_parameter K hL hπ ht, K.dist_sq _ _ _ _ hr.le zero_le_one]
  dsimp only [L]
  field_simp [hr.ne']
  ring

/-- Adding a constant to the chord's corrected profile produces the nonnegative
concave function to which the perspective inequality applies. -/
theorem concaveOn_compensated_profile (K : MetricCone P C) {σ : ℝ → P} (hσ : IsGeodesic σ)
    (w : P) {k : ℝ} (hL : 0 < dist (σ 0) (σ 1)) (hπ : dist (σ 0) (σ 1) < π)
    (hcone : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun s ↦ coneProfile K σ w s -
      k / 2 * dist (lift K σ 1 0) (lift K σ 1 1) ^ 2 * s ^ 2)) :
    let L := dist (σ 0) (σ 1)
    ConcaveOn ℝ (Icc (0 : ℝ) 1)
      (fun s ↦ coneProfile K σ w s + 2 * k * sin (L / 2) ^ 2 * (1 - s ^ 2)) := by
  intro L
  have hh := isGeodesicBetween_lift_equal K hσ hL hπ zero_lt_one
  apply (hcone.add_const (2 * k * sin (L / 2) ^ 2)).congr
  intro t _
  simp only [Pi.add_apply]
  rw [hh.2.1, hh.2.2, K.dist_unit_eq_two_sin]
  dsimp only [L]
  ring

/-- The cosine deficit of distance to a fixed observer varies by at most intrinsic
speed times the change in the geodesic parameter, including zero speed. -/
theorem abs_sub_observer_cosine_le {σ : ℝ → P} (hσ : IsGeodesic σ) (w : P) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    |(1 - cos (dist (σ a) w)) - (1 - cos (dist (σ b) w))| ≤ dist (σ 0) (σ 1) * |a - b| := by
  rw [show (1 - cos (dist (σ a) w)) - (1 - cos (dist (σ b) w)) =
    -(cos (dist (σ a) w) - cos (dist (σ b) w)) by ring, abs_neg]
  calc
    _ ≤ |dist (σ a) w - dist (σ b) w| := abs_cos_sub_cos_le _ _
    _ ≤ dist (σ a) (σ b) := abs_dist_sub_le _ _ _
    _ = _ := by rw [hσ.dist_eq a ha b hb, abs_sub_comm, mul_comm]

end EVIPaper.UnitChord
