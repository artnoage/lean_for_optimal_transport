module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordParameters
public import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Author: codex. Angular derivatives of the radial correction for a unit chord. -/

@[expose] public section
namespace EVIPaper.UnitChord

open Real Set

/-- A linear combination of cosine, sine and secant, in the angle coordinate. -/
noncomputable def radialTrigProfile (A B G z : ℝ) : ℝ := A * cos z + B * sin z + G / cos z

private noncomputable def radialTrigSlope (A B G z : ℝ) : ℝ :=
  -A * sin z + B * cos z + G * (sin z / cos z ^ 2)

private theorem radialTrig_derivatives (A B G z : ℝ) (hz : cos z ≠ 0) :
    HasDerivAt (radialTrigProfile A B G) (radialTrigSlope A B G z) z ∧
      HasDerivAt (radialTrigSlope A B G) (-radialTrigProfile A B G z + 2 * G / cos z ^ 3) z := by
  have hc := hasDerivAt_cos z
  have hs := hasDerivAt_sin z
  constructor
  · apply (((hc.const_mul A).add (hs.const_mul B)).add ((hasDerivAt_const z G).div hc hz)).congr_deriv
    dsimp [radialTrigSlope]
    ring
  · apply (((hs.const_mul (-A)).add (hc.const_mul B)).add
      ((hs.div (hc.pow 2) (pow_ne_zero _ hz)).const_mul G)).congr_deriv
    dsimp [radialTrigProfile]
    field_simp [hz]
    linear_combination 2 * G * (sin_sq_add_cos_sq z)

/-- A bound on the angular second derivative yields concavity in affine time after
subtracting the quadratic with squared speed `L ^ 2`. -/
theorem concaveOn_radialTrigProfile (A B G L K : ℝ)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, cos (angle L t) ≠ 0)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      -radialTrigProfile A B G (angle L t) + 2 * G / cos (angle L t) ^ 3 ≤ K) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦
      1 + radialTrigProfile A B G (angle L t) - K / 2 * L ^ 2 * t ^ 2) := by
  let f₁ := fun t ↦ radialTrigSlope A B G (angle L t) * L - K * L ^ 2 * t
  let f₂ := fun t ↦ ((-radialTrigProfile A B G (angle L t) + 2 * G / cos (angle L t) ^ 3) - K) * L ^ 2
  have hθ (t : ℝ) : HasDerivAt (angle L) L t := by
    change HasDerivAt (fun y : ℝ ↦ (y - 1 / 2) * L) L t
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).sub_const (1 / 2)).mul_const L
  have hd₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun y ↦
      1 + radialTrigProfile A B G (angle L y) - K / 2 * L ^ 2 * y ^ 2) (f₁ t) t := by
    have hd := ((radialTrig_derivatives A B G _ (hc t ht)).1.comp t (hθ t)).const_add 1
    apply (hd.sub (((hasDerivAt_id t).pow 2).const_mul (K / 2 * L ^ 2))).congr_deriv
    dsimp [f₁]
    ring
  have hd₂ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt f₁ (f₂ t) t := by
    have hd := ((radialTrig_derivatives A B G _ (hc t ht)).2.comp t (hθ t)).mul_const L
    apply (hd.sub ((hasDerivAt_id t).const_mul (K * L ^ 2))).congr_deriv
    dsimp [f₂]
    ring
  exact concaveOn_of_hasDerivWithinAt2_nonpos (f' := f₁) (f'' := f₂) (convex_Icc 0 1)
    (fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd₁ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ (hd₂ t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht ↦ mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hbound t (interior_subset ht))) (sq_nonneg L))

end EVIPaper.UnitChord
