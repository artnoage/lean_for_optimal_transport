module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Planar

/-! codex. The angular time, radius and affine parameter of a chord with unit endpoint
radii, and the constants for transferring observer semiconcavity to the base. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Real Set

noncomputable def angle (L t : ℝ) := (t - 1 / 2) * L
noncomputable def radius (L t : ℝ) := cos (L / 2) / cos (angle L t)
noncomputable def parameter (L t : ℝ) := 1 / 2 + tan (angle L t) / (2 * tan (L / 2))

/-- Curvature bound for one minus the cosine of the observer distance. -/
noncomputable def cosineBound (D k : ℝ) :=
  (1 + 4 * k * sin (D / 2) ^ 2) / (2 * cos (D / 2)) + k / cos (D / 2) ^ 2

/-- Curvature bound for half the squared observer distance on the base. -/
noncomputable def observerBound (D k : ℝ) :=
  D / sin D * cosineBound D k + (sin D - D * cos D) / sin D ^ 3

theorem cos_half_pos {L : ℝ} (hL : 0 ≤ L) (hπ : L < π) : 0 < cos (L / 2) :=
  cos_pos_of_mem_Ioo ⟨by linarith only [pi_pos, hL], by linarith only [hπ]⟩

theorem sin_half_pos {L : ℝ} (hL : 0 < L) (hπ : L < π) : 0 < sin (L / 2) :=
  sin_pos_of_pos_of_lt_pi (half_pos hL) (by linarith only [pi_pos, hπ])

theorem abs_angle_le_half {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (0 : ℝ) 1) :
    |angle L t| ≤ L / 2 := by
  rw [angle, abs_mul, abs_of_nonneg hL]
  have ht' : |t - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  calc
    _ ≤ (1 / 2 : ℝ) * L := mul_le_mul_of_nonneg_right ht' hL
    _ = _ := by ring

theorem cos_half_le_cos_angle {L t : ℝ} (hL : 0 ≤ L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    cos (L / 2) ≤ cos (angle L t) := by
  rw [← cos_abs (angle L t)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hπ, pi_pos])
    (abs_angle_le_half hL ht)

theorem cos_angle_pos {L t : ℝ} (hL : 0 ≤ L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < cos (angle L t) := (cos_half_pos hL hπ).trans_le (cos_half_le_cos_angle hL hπ ht)

theorem radius_pos {L t : ℝ} (hL : 0 ≤ L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < radius L t := div_pos (cos_half_pos hL hπ) (cos_angle_pos hL hπ ht)

theorem radius_le_one {L t : ℝ} (hL : 0 ≤ L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    radius L t ≤ 1 := (div_le_one (cos_angle_pos hL hπ ht)).mpr (cos_half_le_cos_angle hL hπ ht)

theorem cos_half_le_radius {L t : ℝ} (hL : 0 ≤ L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    cos (L / 2) ≤ radius L t :=
  (le_div_iff₀ (cos_angle_pos hL hπ ht)).mpr
    (mul_le_of_le_one_right (cos_half_pos hL hπ).le (cos_le_one _))

theorem cosineBound_nonneg {D k : ℝ} (hD : 0 ≤ D) (hπ : D < π) (hk : 0 ≤ k) :
    0 ≤ cosineBound D k := by
  have hc := cos_half_pos hD hπ
  unfold cosineBound
  positivity

end EVIPaper.UnitChord
