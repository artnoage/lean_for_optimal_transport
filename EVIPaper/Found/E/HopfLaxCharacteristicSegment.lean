module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicTime
public import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic

/-!
Author: codex. Signed characteristic angles and segment monotonicity.

The elapsed times may have either sign. Positivity of the two characteristic factors gives
angle monotonicity and segment membership at intermediate times. The distance identity and
angle bounds require no factor hypothesis. The distance and segment statements include zero
gradient and equal times. Segment membership follows from convex combinations of angles.
-/

@[expose] public section

namespace EVIPaper

open Set

variable {E : Type*} [NormedAddCommGroup E]

/-- The signed angle of the characteristic relative to its initial direction. -/
noncomputable def hopfLaxCharAngle (τ a : ℝ) (p : E) : ℝ :=
  Real.arctan (τ / hopfLaxCharFactor τ a * ‖p‖)

@[simp] theorem hopfLaxCharAngle_zero_gradient (τ a : ℝ) :
    hopfLaxCharAngle τ a (0 : E) = 0 := by
  simp [hopfLaxCharAngle]

@[simp] theorem hopfLaxCharAngle_zero (a : ℝ) (p : E) :
    hopfLaxCharAngle 0 a p = 0 := by
  simp [hopfLaxCharAngle]

/-- The characteristic moves on one affine line, with its signed angle as parameter. -/
theorem hopfLaxCharTarget_eq_angle [NormedSpace ℝ E] (τ a : ℝ) (p x : E) :
    hopfLaxCharTarget τ a p x = x + hopfLaxCharAngle τ a p • (‖p‖⁻¹ • p) := by
  rw [hopfLaxCharTarget, radialArctan_real_smul]
  rfl

/-- The angle remains on the principal arctangent branch at every signed elapsed time. -/
theorem hopfLaxCharAngle_mem_Ioo (τ a : ℝ) (p : E) :
    hopfLaxCharAngle τ a p ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
  ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩

/-- Exact target distance in angle coordinates, including the constant zero-gradient curve. -/
theorem dist_hopfLaxCharTarget_eq_abs [NormedSpace ℝ E] (τ σ a : ℝ) (p x : E) :
    dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) =
      |hopfLaxCharAngle τ a p - hopfLaxCharAngle σ a p| := by
  by_cases hp : p = 0
  · simp [hp]
  have hn : ‖p‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hunit : ‖‖p‖⁻¹ • p‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg p), inv_mul_cancel₀ hn]
  rw [hopfLaxCharTarget_eq_angle, hopfLaxCharTarget_eq_angle, dist_eq_norm,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, hunit, mul_one]

/-- The two targets always have distance strictly smaller than `π`. -/
theorem dist_hopfLaxCharTarget_lt_pi [NormedSpace ℝ E] (τ σ a : ℝ) (p x : E) :
    dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) < Real.pi := by
  rw [dist_hopfLaxCharTarget_eq_abs, abs_lt]
  have hτ := hopfLaxCharAngle_mem_Ioo τ a p
  have hσ := hopfLaxCharAngle_mem_Ioo σ a p
  constructor <;> linarith [hτ.1, hτ.2, hσ.1, hσ.2]

/-- The characteristic factor is affine in signed elapsed time. -/
theorem hopfLaxCharFactor_interpolate (τ σ a θ : ℝ) :
    hopfLaxCharFactor ((1 - θ) * τ + θ * σ) a =
      (1 - θ) * hopfLaxCharFactor τ a + θ * hopfLaxCharFactor σ a := by
  unfold hopfLaxCharFactor
  ring

/-- Positive endpoint factors remain positive under closed convex interpolation. -/
theorem hopfLaxCharFactor_pos_interpolate {τ σ a θ : ℝ} (hθ : θ ∈ Icc 0 1)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    0 < hopfLaxCharFactor ((1 - θ) * τ + θ * σ) a := by
  rw [hopfLaxCharFactor_interpolate]
  rcases eq_or_lt_of_le hθ.1 with hzero | hpos
  · simp [← hzero, hτ]
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hθ.2) hτ.le) (mul_pos hpos hσ)

/-- The signed angle is monotone between two times with positive factors. -/
theorem hopfLaxCharAngle_le {τ σ a : ℝ} (p : E) (hτσ : τ ≤ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharAngle τ a p ≤ hopfLaxCharAngle σ a p := by
  apply Real.arctan_le_arctan_iff.mpr
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg p)
  apply (div_le_div_iff₀ hτ hσ).mpr
  unfold hopfLaxCharFactor
  nlinarith

/-- Strict time ordering gives strict angle ordering when the gradient is nonzero. -/
theorem hopfLaxCharAngle_lt {τ σ a : ℝ} {p : E} (hp : p ≠ 0) (hτσ : τ < σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharAngle τ a p < hopfLaxCharAngle σ a p := by
  apply Real.arctan_lt_arctan_iff.mpr
  apply mul_lt_mul_of_pos_right _ (norm_pos_iff.mpr hp)
  apply (div_lt_div_iff₀ hτ hσ).mpr
  unfold hopfLaxCharFactor
  nlinarith

/-- The angle is monotone on the entire positive-factor time interval. -/
theorem monotoneOn_hopfLaxCharAngle (a : ℝ) (p : E) :
    MonotoneOn (fun τ ↦ hopfLaxCharAngle τ a p) {τ | 0 < hopfLaxCharFactor τ a} :=
  fun _ hτ _ hσ hτσ ↦ hopfLaxCharAngle_le p hτσ hτ hσ

/-- Positive factors at the endpoints give a positive factor at every intermediate time. -/
theorem hopfLaxCharFactor_pos_of_mem_Icc {τ t σ a : ℝ} (ht : t ∈ Icc τ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    0 < hopfLaxCharFactor t a := by
  unfold hopfLaxCharFactor at *
  rcases le_total 0 a with ha | ha
  · nlinarith [mul_nonneg ha (sub_nonneg.mpr ht.1)]
  · nlinarith [mul_nonneg (neg_nonneg.mpr ha) (sub_nonneg.mpr ht.2)]

/-- Every intermediate signed time has its angle between the two endpoint angles. -/
theorem hopfLaxCharAngle_mem_Icc {τ t σ a : ℝ} (p : E) (ht : t ∈ Icc τ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharAngle t a p ∈ Icc (hopfLaxCharAngle τ a p) (hopfLaxCharAngle σ a p) := by
  have hmid := hopfLaxCharFactor_pos_of_mem_Icc ht hτ hσ
  exact ⟨hopfLaxCharAngle_le p ht.1 hτ hmid, hopfLaxCharAngle_le p ht.2 hmid hσ⟩

/-- Angle monotonicity along a closed convex interpolation of signed times. -/
theorem hopfLaxCharAngle_interpolate_mem_Icc {τ σ a θ : ℝ} (p : E) (hτσ : τ ≤ σ)
    (hθ : θ ∈ Icc 0 1) (hτ : 0 < hopfLaxCharFactor τ a)
    (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharAngle ((1 - θ) * τ + θ * σ) a p ∈
      Icc (hopfLaxCharAngle τ a p) (hopfLaxCharAngle σ a p) := by
  apply hopfLaxCharAngle_mem_Icc p _ hτ hσ
  constructor
  · nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hτσ)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hτσ)]

variable [NormedSpace ℝ E]

/-- Ordered target distance equals the forward angle increment, including equal times. -/
theorem dist_hopfLaxCharTarget_eq_sub {τ σ a : ℝ} (p x : E) (hτσ : τ ≤ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) =
      hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p := by
  rw [dist_hopfLaxCharTarget_eq_abs,
    abs_of_nonpos (sub_nonpos.mpr (hopfLaxCharAngle_le p hτσ hτ hσ))]
  ring

/-- An intermediate characteristic target belongs to the ordinary affine segment between
the two endpoint targets. The statement includes zero gradient and equal endpoints. -/
theorem hopfLaxCharTarget_mem_segment {τ t σ a : ℝ} (p x : E) (ht : t ∈ Icc τ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharTarget t a p x ∈
      segment ℝ (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) := by
  have hangle := hopfLaxCharAngle_mem_Icc p ht hτ hσ
  obtain ⟨r, s, hr, hs, hrs, heq⟩ := Icc_subset_segment hangle
  have hlin : r * hopfLaxCharAngle τ a p + s * hopfLaxCharAngle σ a p =
      hopfLaxCharAngle t a p := by simpa only [smul_eq_mul] using heq
  refine ⟨r, s, hr, hs, hrs, ?_⟩
  simp only [hopfLaxCharTarget_eq_angle]
  calc
    r • (x + hopfLaxCharAngle τ a p • (‖p‖⁻¹ • p)) +
        s • (x + hopfLaxCharAngle σ a p • (‖p‖⁻¹ • p)) =
      (r + s) • x +
        (r * hopfLaxCharAngle τ a p + s * hopfLaxCharAngle σ a p) • (‖p‖⁻¹ • p) := by
          simp only [smul_add, smul_smul, add_mul, add_smul, mul_assoc]
          abel
    _ = x + hopfLaxCharAngle t a p • (‖p‖⁻¹ • p) := by rw [hrs, hlin, one_smul]

/-- Convex interpolation of signed times gives a point of the segment of targets. -/
theorem hopfLaxCharTarget_interpolate_mem_segment {τ σ a θ : ℝ} (p x : E)
    (hτσ : τ ≤ σ) (hθ : θ ∈ Icc 0 1) (hτ : 0 < hopfLaxCharFactor τ a)
    (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharTarget ((1 - θ) * τ + θ * σ) a p x ∈
      segment ℝ (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) := by
  apply hopfLaxCharTarget_mem_segment p x _ hτ hσ
  constructor
  · nlinarith [mul_nonneg hθ.1 (sub_nonneg.mpr hτσ)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hθ.2) (sub_nonneg.mpr hτσ)]

/-- Convex domains containing both endpoint targets contain every intermediate target. -/
theorem hopfLaxCharTarget_mem_convex {S : Set E} (hS : Convex ℝ S) {τ t σ a : ℝ}
    (p x : E) (ht : t ∈ Icc τ σ) (hτ : 0 < hopfLaxCharFactor τ a)
    (hσ : 0 < hopfLaxCharFactor σ a) (hxτ : hopfLaxCharTarget τ a p x ∈ S)
    (hxσ : hopfLaxCharTarget σ a p x ∈ S) : hopfLaxCharTarget t a p x ∈ S :=
  hS.segment_subset hxτ hxσ (hopfLaxCharTarget_mem_segment p x ht hτ hσ)

/-- Each of the two distances from an intermediate target is bounded by the endpoint
distance. No strict ordering of times or nonzero gradient is required. -/
theorem dist_hopfLaxCharTarget_le_of_mem_Icc {τ t σ a : ℝ} (p x : E) (ht : t ∈ Icc τ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    dist (hopfLaxCharTarget t a p x) (hopfLaxCharTarget τ a p x) ≤
        dist (hopfLaxCharTarget σ a p x) (hopfLaxCharTarget τ a p x) ∧
      dist (hopfLaxCharTarget σ a p x) (hopfLaxCharTarget t a p x) ≤
        dist (hopfLaxCharTarget σ a p x) (hopfLaxCharTarget τ a p x) := by
  have hangle := hopfLaxCharAngle_mem_Icc p ht hτ hσ
  simp only [dist_hopfLaxCharTarget_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hangle.1), abs_of_nonneg (sub_nonneg.mpr hangle.2),
    abs_of_nonneg (sub_nonneg.mpr (hangle.1.trans hangle.2))]
  constructor <;> linarith [hangle.1, hangle.2]

/-- The intermediate target splits the endpoint distance exactly into two nonnegative
angle increments. This also certifies the degenerate equal-time and zero-gradient cases. -/
theorem dist_hopfLaxCharTarget_add_dist {τ t σ a : ℝ} (p x : E) (ht : t ∈ Icc τ σ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget t a p x) +
        dist (hopfLaxCharTarget t a p x) (hopfLaxCharTarget σ a p x) =
      dist (hopfLaxCharTarget τ a p x) (hopfLaxCharTarget σ a p x) := by
  have hmid := hopfLaxCharFactor_pos_of_mem_Icc ht hτ hσ
  rw [dist_hopfLaxCharTarget_eq_sub p x ht.1 hτ hmid,
    dist_hopfLaxCharTarget_eq_sub p x ht.2 hmid hσ,
    dist_hopfLaxCharTarget_eq_sub p x (ht.1.trans ht.2) hτ hσ]
  ring

end EVIPaper
