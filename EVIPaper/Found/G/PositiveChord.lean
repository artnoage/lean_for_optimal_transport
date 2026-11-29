module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Planar

/-! # The angular parametrization of a chord with positive endpoint radii

The sine formulas are those of Laschos–Mielke, Theorem 2.7. The inverse takes
the polar angle of the affine chord and divides it by its opening angle.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.PositiveChord

open Real Set Sec3

/-- Common denominator in the angle-to-time and angle-to-radius formulas. -/
noncomputable def denominator (a b L t : ℝ) : ℝ :=
  a * sin (t * L) + b * sin (L - t * L)

/-- The affine chord time corresponding to angular time t. -/
noncomputable def parameter (a b L t : ℝ) : ℝ :=
  a * sin (t * L) / denominator a b L t

/-- The radius at angular time t. -/
noncomputable def radius (a b L t : ℝ) : ℝ :=
  a * b * sin L / denominator a b L t

private theorem angle_mem {L t : ℝ} (hL : 0 ≤ L) (ht : t ∈ Icc (0 : ℝ) 1) :
    t * L ∈ Icc 0 L :=
  ⟨mul_nonneg ht.1 hL, mul_le_of_le_one_left hL ht.2⟩

private theorem denominator_pos {a b L t : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hL : 0 < L) (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) : 0 < denominator a b L t := by
  rcases ht.1.eq_or_lt with h | h
  · subst t
    simpa [denominator] using mul_pos hb (sin_pos_of_pos_of_lt_pi hL hπ)
  · have hθ := angle_mem hL.le ht
    exact add_pos_of_pos_of_nonneg
      (mul_pos ha (sin_pos_of_pos_of_lt_pi (mul_pos h hL) (hθ.2.trans_lt hπ)))
      (mul_nonneg hb.le (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ.2) (by linarith [hθ.1])))

/-- The positive intersection supplied by the planar sector lemma has these explicit coordinates. -/
theorem coordinates {a b L t : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hπ : L < π)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    parameter a b L t ∈ Icc (0 : ℝ) 1 ∧ 0 < radius a b L t ∧
      seg (polar 0 a) (polar L b) (parameter a b L t) = polar (t * L) (radius a b L t) := by
  have hd := (denominator_pos ha hb hL hπ ht).ne'
  obtain ⟨u, hu, r, hr, hw⟩ := segment_point hL hπ ha hb (angle_mem hL.le ht)
  have hRe := congrArg Complex.re hw
  have hIm := congrArg Complex.im hw
  simp only [seg, Complex.add_re, Complex.smul_re, smul_eq_mul, polar_re, cos_zero, mul_one] at hRe
  simp only [seg, Complex.add_im, Complex.smul_im, smul_eq_mul, polar_im, sin_zero,
    mul_zero, zero_add] at hIm
  have eu : u = parameter a b L t := by
    apply (eq_div_iff hd).mpr
    unfold denominator
    rw [sin_sub]
    linear_combination -sin (t * L) * hRe + cos (t * L) * hIm
  have er : r = radius a b L t := by
    apply (eq_div_iff hd).mpr
    unfold denominator
    rw [sin_sub]
    linear_combination (b * cos L - a) * hIm - b * sin L * hRe
  exact eu ▸ er ▸ ⟨hu, hr, hw⟩

theorem parameter_ends {a b L : ℝ} (ha : 0 < a) (hL : 0 < L) (hπ : L < π) :
    parameter a b L 0 = 0 ∧ parameter a b L 1 = 1 := by
  have h := mul_pos ha (sin_pos_of_pos_of_lt_pi hL hπ)
  simp [parameter, denominator, h.ne']

/-- The angular time is recovered from the principal argument on the sector. -/
theorem inverse_parameter {a b L t : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L)
    (hπ : L < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    (seg (polar 0 a) (polar L b) (parameter a b L t)).arg / L = t := by
  obtain ⟨_, hr, hw⟩ := coordinates ha hb hL hπ ht
  have hθ := angle_mem hL.le ht
  rw [hw, arg_polar hr hθ.1 (hθ.2.trans hπ.le), mul_div_cancel_right₀ t hL.ne']

/-- Angular time runs in the same direction as affine chord time, also across the right angle. -/
theorem parameter_strictMonoOn {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hπ : L < π) :
    StrictMonoOn (parameter a b L) (Icc (0 : ℝ) 1) := by
  intro s hs t ht hst
  apply (div_lt_div_iff₀ (denominator_pos ha hb hL hπ hs) (denominator_pos ha hb hL hπ ht)).mpr
  rw [← sub_pos]
  have hdiff : 0 < t * L - s * L := sub_pos.mpr (mul_lt_mul_of_pos_right hst hL)
  have hbound : t * L - s * L < π := by linarith [(angle_mem hL.le ht).2, (angle_mem hL.le hs).1]
  calc
    0 < a * b * sin L * sin (t * L - s * L) :=
      mul_pos (mul_pos (mul_pos ha hb) (sin_pos_of_pos_of_lt_pi hL hπ))
        (sin_pos_of_pos_of_lt_pi hdiff hbound)
    _ = _ := by simp only [denominator, sin_sub]; ring

/-- The sine reparametrization covers every affine chord time exactly once. -/
theorem parameter_bijOn {a b L : ℝ} (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (hπ : L < π) :
    BijOn (parameter a b L) (Icc (0 : ℝ) 1) (Icc 0 1) := by
  refine ⟨fun _ ht ↦ (coordinates ha hb hL hπ ht).1, (parameter_strictMonoOn ha hb hL hπ).injOn, ?_⟩
  have hc : ContinuousOn (parameter a b L) (Icc (0 : ℝ) 1) := by
    apply ContinuousOn.div
    · fun_prop
    · unfold denominator
      fun_prop
    · exact fun t ht ↦ (denominator_pos ha hb hL hπ ht).ne'
  obtain ⟨h0, h1⟩ := parameter_ends (b := b) ha hL hπ
  intro u hu
  exact intermediate_value_Icc zero_le_one hc (by simpa only [h0, h1] using hu)

end EVIPaper.PositiveChord
