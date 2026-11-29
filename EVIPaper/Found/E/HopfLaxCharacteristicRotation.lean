module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicSegment
public import EVIPaper.Found.E.HopfLaxRestrictionCost
public import EVIPaper.Found.G.Planar

/-! Author: codex. The rotated planar chord of a signed Hopf–Lax characteristic. -/

@[expose] public section
namespace EVIPaper

open Sec3 Set

variable {E : Type*} [NormedAddCommGroup E]

/-- Rotate the planar characteristic chord so its endpoint rays have opposite angles. -/
noncomputable def hopfLaxCharRotatedChord (τ σ a : ℝ) (p : E) (t : ℝ) : ℂ :=
  let δ := (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2
  seg (polar (-δ) (hopfLaxCharGrowth τ a p)) (polar δ (hopfLaxCharGrowth σ a p)) t

private theorem polar_rotate (θ r b : ℝ) : polar (-b) 1 * polar θ r = polar (θ - b) r := by
  apply Complex.ext <;>
    simp only [Complex.mul_re, Complex.mul_im, polar_re, polar_im, Real.cos_sub, Real.sin_sub,
      Real.cos_neg, Real.sin_neg, one_mul] <;> ring

private theorem cartesian_eq_polar {r a : ℝ} (p : E) (hf : 0 < hopfLaxCharFactor r a) :
    (⟨hopfLaxCharFactor r a, r * ‖p‖⟩ : ℂ) =
      polar (hopfLaxCharAngle r a p) (hopfLaxCharGrowth r a p) := by
  obtain ⟨hre, him⟩ := hopfLaxCharGrowth_polar p hf
  exact Complex.ext hre.symm him.symm

/-- The symmetric polar chord is the actual affine Cartesian characteristic rotated by
the negative mean endpoint angle, for every real interpolation coefficient. -/
theorem hopfLaxCharRotatedChord_eq_rotation {τ σ a : ℝ} (p : E) (t : ℝ)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    let r := (1 - t) * τ + t * σ
    let b := (hopfLaxCharAngle τ a p + hopfLaxCharAngle σ a p) / 2
    hopfLaxCharRotatedChord τ σ a p t =
      polar (-b) 1 * (⟨hopfLaxCharFactor r a, r * ‖p‖⟩ : ℂ) := by
  intro r b
  let w (s : ℝ) : ℂ := ⟨hopfLaxCharFactor s a, s * ‖p‖⟩
  have hw : w r = seg (w τ) (w σ) t := by
    apply Complex.ext
    · simp only [w, seg, Complex.add_re, Complex.smul_re, smul_eq_mul]
      exact hopfLaxCharFactor_interpolate τ σ a t
    · simp only [w, seg, Complex.add_im, Complex.smul_im, smul_eq_mul, r]
      ring
  change _ = polar (-b) 1 * w r
  rw [hw, show polar (-b) 1 * seg (w τ) (w σ) t =
      seg (polar (-b) 1 * w τ) (polar (-b) 1 * w σ) t by simp [seg, mul_add]; ring]
  rw [show w τ = _ from cartesian_eq_polar p hτ, show w σ = _ from cartesian_eq_polar p hσ,
    polar_rotate, polar_rotate]
  rw [show hopfLaxCharAngle τ a p - b = -((hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2)
      by dsimp only [b]; ring,
    show hopfLaxCharAngle σ a p - b = (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2
      by dsimp only [b]; ring]
  rfl

/-- The real and imaginary components of the symmetric chord. -/
theorem hopfLaxCharRotatedChord_coordinates (τ σ a : ℝ) (p : E) (t : ℝ) :
    let δ := (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2
    let q₀ := hopfLaxCharGrowth τ a p
    let q₁ := hopfLaxCharGrowth σ a p
    let z := hopfLaxCharRotatedChord τ σ a p t
    z.re = ((1 - t) * q₀ + t * q₁) * Real.cos δ ∧
      z.im = (t * q₁ - (1 - t) * q₀) * Real.sin δ := by
  constructor
  · simp only [hopfLaxCharRotatedChord, seg, Complex.add_re, Complex.smul_re,
      smul_eq_mul, polar_re, Real.cos_neg]
    ring
  · simp only [hopfLaxCharRotatedChord, seg, Complex.add_im, Complex.smul_im,
      smul_eq_mul, polar_im, Real.sin_neg]
    ring

/-- At positive endpoint factors every point of the closed chord has positive real part. -/
theorem hopfLaxCharRotatedChord_re_pos {τ σ a t : ℝ} (p : E) (ht : t ∈ Icc 0 1)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    0 < (hopfLaxCharRotatedChord τ σ a p t).re := by
  rw [(hopfLaxCharRotatedChord_coordinates τ σ a p t).1]
  apply mul_pos
  · rcases ht.1.eq_or_lt with heq | htpos
    · rw [← heq]
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using hopfLaxCharGrowth_pos p hτ
    · exact add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr ht.2) (hopfLaxCharGrowth_nonneg _ _ _))
        (mul_pos htpos (hopfLaxCharGrowth_pos p hσ))
  · have h₀ := hopfLaxCharAngle_mem_Ioo τ a p
    have h₁ := hopfLaxCharAngle_mem_Ioo σ a p
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [h₀.2, h₁.1], by linarith [h₀.1, h₁.2]⟩

/-- Radius and principal argument of the rotated characteristic chord. -/
theorem hopfLaxCharRotatedChord_polar {τ σ a t : ℝ} (p : E) (ht : t ∈ Icc 0 1)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    let r := (1 - t) * τ + t * σ
    let b := (hopfLaxCharAngle τ a p + hopfLaxCharAngle σ a p) / 2
    let z := hopfLaxCharRotatedChord τ σ a p t
    ‖z‖ = hopfLaxCharGrowth r a p ∧ z.arg = hopfLaxCharAngle r a p - b := by
  intro r b z
  have hf : 0 < hopfLaxCharFactor r a := hopfLaxCharFactor_pos_interpolate ht hτ hσ
  have hq := hopfLaxCharGrowth_pos p hf
  have hz : z = polar (hopfLaxCharAngle r a p - b) (hopfLaxCharGrowth r a p) := by
    rw [show z = _ from hopfLaxCharRotatedChord_eq_rotation p t hτ hσ,
      cartesian_eq_polar p hf, polar_rotate]
  rw [hz, norm_polar _ hq.le]
  refine ⟨rfl, ?_⟩
  rw [polar_eq_mul_exp, Complex.exp_mul_I]
  apply Complex.arg_mul_cos_add_sin_mul_I hq
  have h₀ := hopfLaxCharAngle_mem_Ioo τ a p
  have h₁ := hopfLaxCharAngle_mem_Ioo σ a p
  have hr := hopfLaxCharAngle_mem_Ioo r a p
  dsimp only [b]
  exact ⟨by linarith [h₀.2, h₁.2, hr.1], by linarith [h₀.1, h₁.1, hr.2]⟩

/-- The argument stays between the two endpoint rays, strictly inside the right half-plane. -/
theorem hopfLaxCharRotatedChord_arg_mem {τ σ a t : ℝ} (p : E) (hτσ : τ ≤ σ) (ht : t ∈ Icc 0 1)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    let δ := (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2
    (hopfLaxCharRotatedChord τ σ a p t).arg ∈ Icc (-δ) δ ∧
      Icc (-δ) δ ⊆ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  intro δ
  let r := (1 - t) * τ + t * σ
  have h₁ : τ ≤ r := by dsimp [r]; nlinarith only [mul_nonneg ht.1 (sub_nonneg.mpr hτσ)]
  have h₂ : r ≤ σ := by
    dsimp [r]
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hτσ)]
  have hf := hopfLaxCharFactor_pos_interpolate ht hτ hσ
  constructor
  · rw [(hopfLaxCharRotatedChord_polar p ht hτ hσ).2]
    have hlo := hopfLaxCharAngle_le p h₁ hτ hf
    have hhi := hopfLaxCharAngle_le p h₂ hf hσ
    dsimp only [r] at hlo hhi
    exact ⟨by dsimp [δ]; linarith, by dsimp [δ]; linarith⟩
  · intro v hv
    have h₀ := (hopfLaxCharAngle_mem_Ioo τ a p).1
    have hσ' := (hopfLaxCharAngle_mem_Ioo σ a p).2
    have hd : δ < Real.pi / 2 := by dsimp [δ]; linarith
    exact ⟨by linarith [hv.1], hv.2.trans_lt hd⟩

variable [NormedSpace ℝ E]

/-- The argument measures the base displacement from the first endpoint, also for zero gradient. -/
theorem hopfLaxCharTarget_eq_rotatedChord_arg {τ σ a t : ℝ} (p x : E) (ht : t ∈ Icc 0 1)
    (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    hopfLaxCharTarget ((1 - t) * τ + t * σ) a p x = hopfLaxCharTarget τ a p x +
      ((hopfLaxCharRotatedChord τ σ a p t).arg +
        (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p) / 2) • (‖p‖⁻¹ • p) := by
  rw [(hopfLaxCharRotatedChord_polar p ht hτ hσ).2]
  rw [hopfLaxCharTarget_eq_angle, hopfLaxCharTarget_eq_angle, add_assoc, ← add_smul]
  congr 2
  ring

/-- For strict time ordering and nonzero gradient, the endpoint displacement gives
the same unit direction as the gradient. -/
theorem hopfLaxChar_unit_eq_normalized_target_sub {τ σ a : ℝ} {p : E} (x : E) (hp : p ≠ 0)
    (hτσ : τ < σ) (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    ‖p‖⁻¹ • p = (hopfLaxCharAngle σ a p - hopfLaxCharAngle τ a p)⁻¹ •
      (hopfLaxCharTarget σ a p x - hopfLaxCharTarget τ a p x) := by
  have hpos := sub_pos.mpr (hopfLaxCharAngle_lt hp hτσ hτ hσ)
  rw [hopfLaxCharTarget_eq_angle, hopfLaxCharTarget_eq_angle, add_sub_add_left_eq_sub,
    ← sub_smul, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- With zero gradient the base remains fixed and the radius interpolates affinely. -/
theorem hopfLaxCharTarget_growth_interpolate_zero_gradient {τ σ a t : ℝ} (x : E)
    (ht : t ∈ Icc 0 1) (hτ : 0 < hopfLaxCharFactor τ a) (hσ : 0 < hopfLaxCharFactor σ a) :
    let r := (1 - t) * τ + t * σ
    hopfLaxCharTarget r a 0 x = x ∧ hopfLaxCharGrowth r a (0 : E) =
      (1 - t) * hopfLaxCharGrowth τ a (0 : E) + t * hopfLaxCharGrowth σ a (0 : E) := by
  intro r
  have hf : 0 < hopfLaxCharFactor r a := hopfLaxCharFactor_pos_interpolate ht hτ hσ
  refine ⟨hopfLaxCharTarget_zero_gradient _ _ _, ?_⟩
  simp only [hopfLaxCharGrowth_zero_gradient, abs_of_pos hf, abs_of_pos hτ, abs_of_pos hσ]
  exact hopfLaxCharFactor_interpolate τ σ a t

end EVIPaper
