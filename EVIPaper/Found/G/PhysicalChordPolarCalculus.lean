module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-!
Author: codex. Polar calculus for an affine planar chord.

The Cartesian coordinates are `a + t*c` and `b + t*d`. All polar quantities below
are functions of the same real time parameter. The derivative identities hold in
the ambient real line wherever the real coordinate is positive, so they can be
composed and differentiated locally without choosing new angular branches.
-/

@[expose] public section

namespace EVIPaper.PhysicalChord

/-- Radius of the affine planar chord. -/
noncomputable def radius (a b c d t : ℝ) : ℝ :=
  Real.sqrt ((a + t * c) ^ 2 + (b + t * d) ^ 2)

/-- Signed polar angle on the right half-plane. -/
noncomputable def angle (a b c d t : ℝ) : ℝ :=
  Real.arctan ((b + t * d) / (a + t * c))

/-- Common radial velocity function along the chord. -/
noncomputable def radialVelocity (a b c d t : ℝ) : ℝ :=
  ((a + t * c) * c + (b + t * d) * d) / radius a b c d t

/-- Common angular velocity function along the chord. -/
noncomputable def angularVelocity (a b c d t : ℝ) : ℝ :=
  ((a + t * c) * d - (b + t * d) * c) / radius a b c d t ^ 2

theorem radius_nonneg (a b c d t : ℝ) : 0 ≤ radius a b c d t := Real.sqrt_nonneg _

theorem radius_sq (a b c d t : ℝ) :
    radius a b c d t ^ 2 = (a + t * c) ^ 2 + (b + t * d) ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The radial lower bound requires no sign assumption on the real coordinate. -/
theorem re_le_radius (a b c d t : ℝ) : a + t * c ≤ radius a b c d t :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem radius_pos (a b c d t : ℝ) (h : 0 < a + t * c) : 0 < radius a b c d t :=
  h.trans_le (re_le_radius a b c d t)

theorem angularVelocity_eq_det (a b c d t : ℝ) :
    angularVelocity a b c d t = (a * d - b * c) / radius a b c d t ^ 2 := by
  unfold angularVelocity
  congr 1
  ring

private theorem hasDerivAt_affine (a c t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + t * c) c t := by
  convert ((hasDerivAt_id t).mul_const c).const_add a using 1 <;> simp

/-- The radial velocity is the actual derivative of the radius. -/
theorem hasDerivAt_radius (a b c d t : ℝ) (h : 0 < a + t * c) :
    HasDerivAt (radius a b c d) (radialVelocity a b c d t) t := by
  have hS : (a + t * c) ^ 2 + (b + t * d) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)).ne'
  have hd := (((hasDerivAt_affine a c t).pow 2).add
    ((hasDerivAt_affine b d t).pow 2)).sqrt hS
  convert hd using 1
  · rfl
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    change ((a + t * c) * c + (b + t * d) * d) / radius a b c d t =
      (2 * (a + t * c) * c + 2 * (b + t * d) * d) / (2 * radius a b c d t)
    ring

/-- The angular velocity is the actual derivative of the signed angle. -/
theorem hasDerivAt_angle (a b c d t : ℝ) (h : 0 < a + t * c) :
    HasDerivAt (angle a b c d) (angularVelocity a b c d t) t := by
  have hd := ((hasDerivAt_affine b d t).div (hasDerivAt_affine a c t) h.ne').arctan
  convert hd using 1
  · rfl
  · rw [angularVelocity, radius_sq]
    change ((a + t * c) * d - (b + t * d) * c) /
      ((a + t * c) ^ 2 + (b + t * d) ^ 2) =
      1 / (1 + ((b + t * d) / (a + t * c)) ^ 2) *
        ((d * (a + t * c) - (b + t * d) * c) / (a + t * c) ^ 2)
    have hS : (a + t * c) ^ 2 + (b + t * d) ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos h) (sq_nonneg _)).ne'
    field_simp

/-- The Cartesian squared speed equals the sum of the two polar contributions. -/
theorem velocity_sq (a b c d t : ℝ) (h : 0 < a + t * c) :
    radialVelocity a b c d t ^ 2 +
      radius a b c d t ^ 2 * angularVelocity a b c d t ^ 2 = c ^ 2 + d ^ 2 := by
  have hr : radius a b c d t ≠ 0 := (radius_pos a b c d t h).ne'
  unfold radialVelocity angularVelocity
  field_simp
  rw [radius_sq]
  ring

/-- The radial acceleration is the radius times the squared angular velocity. -/
theorem hasDerivAt_radialVelocity (a b c d t : ℝ) (h : 0 < a + t * c) :
    HasDerivAt (radialVelocity a b c d)
      (radius a b c d t * angularVelocity a b c d t ^ 2) t := by
  have hr : radius a b c d t ≠ 0 := (radius_pos a b c d t h).ne'
  have hd := (((hasDerivAt_affine a c t).mul_const c).add
    ((hasDerivAt_affine b d t).mul_const d)).div (hasDerivAt_radius a b c d t h) hr
  convert hd using 1
  · rfl
  · change radius a b c d t * angularVelocity a b c d t ^ 2 =
      ((c * c + d * d) * radius a b c d t -
        ((a + t * c) * c + (b + t * d) * d) * radialVelocity a b c d t) /
          radius a b c d t ^ 2
    have hv : (a + t * c) * c + (b + t * d) * d =
        radius a b c d t * radialVelocity a b c d t := by
      unfold radialVelocity
      field_simp
    rw [hv, ← pow_two c, ← pow_two d, ← velocity_sq a b c d t h]
    field_simp
    ring

/-- The angular acceleration cancels twice the radial logarithmic velocity. -/
theorem hasDerivAt_angularVelocity (a b c d t : ℝ) (h : 0 < a + t * c) :
    HasDerivAt (angularVelocity a b c d)
      (-2 * radialVelocity a b c d t * angularVelocity a b c d t / radius a b c d t) t := by
  have hr : radius a b c d t ≠ 0 := (radius_pos a b c d t h).ne'
  have hd := (hasDerivAt_const t (a * d - b * c)).div
    ((hasDerivAt_radius a b c d t h).pow 2) (pow_ne_zero 2 hr)
  convert hd using 1
  · funext z
    exact angularVelocity_eq_det a b c d z
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, zero_sub]
    change -2 * radialVelocity a b c d t * angularVelocity a b c d t /
      radius a b c d t =
      -((a * d - b * c) * (2 * radius a b c d t * radialVelocity a b c d t)) /
        (radius a b c d t ^ 2) ^ 2
    rw [angularVelocity_eq_det]
    field_simp

end EVIPaper.PhysicalChord
