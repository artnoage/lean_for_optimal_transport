module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordRadialDerivatives
import Mathlib.Tactic

/-! Author: codex. Uniform scalar curvature bound for the radial terms arising
when a unit cone chord is reparametrized by its base angle. -/

@[expose] public section
namespace EVIPaper.UnitChord

open Real Set

private theorem correction_algebra {a b u v : ℝ} (k : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hu : u ≠ 0) (hcircle : v ^ 2 + u ^ 2 = 1) :
    -(1 + 3 * k * b ^ 2 + k * a ^ 2) / (2 * a) * u + k * b * v + (k - 1) * a / 2 / u =
      -(a / u) / 2 - (1 + 4 * k * b ^ 2) / (2 * (a / u)) +
        2 * k * b ^ 2 * (1 / 2 + (v / u) / (2 * (b / a))) ^ 2 / (a / u) := by
  field_simp [ha, hb, hu]
  ring_nf
  rw [show v ^ 2 = 1 - u ^ 2 by linarith only [hcircle]]
  ring

/-- For `0 < L ≤ D < π`, the uniform scalar bound `cosineBound D k` makes the
radial correction concave on the entire closed time interval. -/
theorem concaveOn_radialCorrection {L D k : ℝ} (hL : 0 < L) (hLD : L ≤ D)
    (hDπ : D < π) (hk : 0 ≤ k) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 - radius L t / 2 -
      (1 + 4 * k * sin (L / 2) ^ 2) / (2 * radius L t) +
      2 * k * sin (L / 2) ^ 2 * (parameter L t) ^ 2 / radius L t -
      cosineBound D k / 2 * L ^ 2 * t ^ 2) := by
  let a := cos (L / 2)
  let b := sin (L / 2)
  let A := -(1 + 3 * k * b ^ 2 + k * a ^ 2) / (2 * a)
  let B := k * b
  let G := (k - 1) * a / 2
  have hπ := hLD.trans_lt hDπ
  have ha : 0 < a := cos_half_pos hL.le hπ
  have hb : 0 < b := sin_half_pos hL hπ
  have hcosD : 0 < cos (D / 2) := cos_half_pos (hL.le.trans hLD) hDπ
  have hDa : cos (D / 2) ≤ a := cos_le_cos_of_nonneg_of_le_pi (by linarith only [hL])
    (by linarith only [hDπ, pi_pos]) (by linarith only [hLD])
  have hbD : b ≤ sin (D / 2) := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith only [hL, pi_pos]) (by linarith only [hDπ]) (by linarith only [hLD])
  have hnum : 1 + 4 * k * b ^ 2 ≤ 1 + 4 * k * sin (D / 2) ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le hbD 2) (show 0 ≤ 4 * k by positivity)]
  have hprofile (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      radialTrigProfile A B G (angle L t) = -(radius L t) / 2 -
        (1 + 4 * k * b ^ 2) / (2 * radius L t) +
        2 * k * b ^ 2 * (parameter L t) ^ 2 / radius L t := by
    simp only [radialTrigProfile, A, B, G, radius, parameter, tan_eq_sin_div_cos]
    exact correction_algebra k ha.ne' hb.ne' (cos_angle_pos hL.le hπ ht).ne'
      (sin_sq_add_cos_sq (angle L t))
  have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      -radialTrigProfile A B G (angle L t) + 2 * G / cos (angle L t) ^ 3 ≤ cosineBound D k := by
    let u := cos (angle L t)
    have hu : 0 < u := cos_angle_pos hL.le hπ ht
    have hu₁ : u ≤ 1 := cos_le_one _
    have hau : a ≤ u := cos_half_le_cos_angle hL.le hπ ht
    have hr := radius_pos hL.le hπ ht
    have hDr := hDa.trans (cos_half_le_radius hL.le hπ ht)
    have hrbound : radius L t / 2 ≤ a / u ^ 3 := calc
      _ ≤ radius L t := by linarith only [hr]
      _ = a / u := rfl
      _ ≤ a / u ^ 3 := by
        apply div_le_div_of_nonneg_left ha.le (pow_pos hu 3)
        simpa only [pow_succ u 2, one_mul] using
          mul_le_mul_of_nonneg_right (pow_le_one₀ hu.le hu₁ : u ^ 2 ≤ 1) hu.le
    have hfirst : (1 + 4 * k * b ^ 2) / (2 * radius L t) ≤
        (1 + 4 * k * sin (D / 2) ^ 2) / (2 * cos (D / 2)) :=
      div_le_div₀ (by positivity) hnum (by positivity) (by linarith only [hDr])
    have hsec : a / u ^ 3 ≤ 1 / cos (D / 2) ^ 2 := calc
      _ ≤ a / a ^ 3 := div_le_div_of_nonneg_left ha.le (pow_pos ha 3) (pow_le_pow_left₀ ha.le hau 3)
      _ = 1 / a ^ 2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hcosD) (pow_le_pow_left₀ hcosD.le hDa 2)
    have hsecond : k * (a / u ^ 3) ≤ k / cos (D / 2) ^ 2 := by
      simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hsec hk
    have hpos : 0 ≤ 2 * k * b ^ 2 * (parameter L t) ^ 2 / radius L t := by positivity
    have hsplit : 2 * G / u ^ 3 = k * (a / u ^ 3) - a / u ^ 3 := by dsimp [G]; ring
    change -radialTrigProfile A B G (angle L t) + 2 * G / u ^ 3 ≤ _
    rw [hprofile t ht, hsplit, cosineBound]
    linarith only [hrbound, hfirst, hsecond, hpos]
  apply (concaveOn_radialTrigProfile A B G L (cosineBound D k)
    (fun t ht ↦ (cos_angle_pos hL.le hπ ht).ne') hbound).congr
  intro t ht
  dsimp only
  rw [hprofile t ht]
  dsimp only [b]
  ring

end EVIPaper.UnitChord
