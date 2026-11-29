module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordParameters
import Mathlib.Tactic

/-! Author: codex. The coefficients and exact polar coordinates of a unit-endpoint chord. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Real Set

/-- The second affine chord coefficient divided by the radius. -/
theorem parameter_div_radius {L t : ℝ} (hL : 0 < L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    parameter L t / radius L t = sin (t * L) / sin L := by
  have hc := cos_half_pos hL.le hπ
  have hs := sin_half_pos hL hπ
  have hθ := cos_angle_pos hL.le hπ ht
  have hsin : sin L = 2 * sin (L / 2) * cos (L / 2) := calc
    sin L = sin (2 * (L / 2)) := by congr 1; ring
    _ = _ := sin_two_mul _
  have harg : t * L = L / 2 + angle L t := by unfold angle; ring
  rw [harg, sin_add, hsin, parameter, radius, tan_eq_sin_div_cos, tan_eq_sin_div_cos]
  field_simp [hc.ne', hs.ne', hθ.ne']

/-- The first affine chord coefficient divided by the radius. -/
theorem one_sub_parameter_div_radius {L t : ℝ} (hL : 0 < L) (hπ : L < π)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - parameter L t) / radius L t = sin ((1 - t) * L) / sin L := by
  have harg : angle L (1 - t) = -angle L t := by unfold angle; ring
  have hs : parameter L (1 - t) = 1 - parameter L t := by
    unfold parameter
    rw [harg, tan_neg]
    ring
  have hr : radius L (1 - t) = radius L t := by simp only [radius, harg, cos_neg]
  simpa only [hs, hr] using parameter_div_radius hL hπ
    (show 1 - t ∈ Icc (0 : ℝ) 1 from ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩)

/-- The ray through angle `t * L` meets the closed affine chord. -/
theorem parameter_mem {L t : ℝ} (hL : 0 < L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    parameter L t ∈ Icc (0 : ℝ) 1 := by
  have hR := radius_pos hL.le hπ ht
  have hs := sin_pos_of_pos_of_lt_pi hL hπ
  have hnon (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ sin (u * L) / sin L :=
    div_nonneg (sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hu.1 hL.le)
      ((mul_le_of_le_one_left hL.le hu.2).trans hπ.le)) hs.le
  constructor
  · simpa only [zero_mul] using (le_div_iff₀ hR).mp
      ((hnon t ht).trans_eq (parameter_div_radius hL hπ ht).symm)
  · apply sub_nonneg.mp
    simpa only [zero_mul] using (le_div_iff₀ hR).mp
      ((hnon (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩).trans_eq
        (one_sub_parameter_div_radius hL hπ ht).symm)

/-- The exact ray and radius of the reparametrized affine chord, including both endpoints. -/
theorem seg_parameter_eq_polar {L t : ℝ} (hL : 0 < L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    Sec3.seg (Sec3.polar 0 1) (Sec3.polar L 1) (parameter L t) =
      Sec3.polar (t * L) (radius L t) := by
  have hR := radius_pos hL.le hπ ht
  have hs := sin_pos_of_pos_of_lt_pi hL hπ
  have h₀ := (div_eq_div_iff hR.ne' hs.ne').mp (one_sub_parameter_div_radius hL hπ ht)
  have h₁ := (div_eq_div_iff hR.ne' hs.ne').mp (parameter_div_radius hL hπ ht)
  apply Complex.ext
  · simp only [Sec3.seg, Complex.add_re, Complex.smul_re, smul_eq_mul, Sec3.polar_re,
      cos_zero, one_mul, mul_one]
    apply mul_right_cancel₀ hs.ne'
    calc
      _ = (1 - parameter L t) * sin L + cos L * (parameter L t * sin L) := by ring
      _ = _ := by rw [h₀, h₁, show (1 - t) * L = L - t * L by ring, sin_sub]; ring
  · simp only [Sec3.seg, Complex.add_im, Complex.smul_im, smul_eq_mul, Sec3.polar_im,
      sin_zero, one_mul, mul_zero, zero_add]
    simpa only [mul_comm (radius L t)] using h₁

end EVIPaper.UnitChord
