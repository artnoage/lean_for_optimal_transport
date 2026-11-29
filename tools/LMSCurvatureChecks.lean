/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.R.LMSCurvature

/-! codex. Nonsmooth and one-dimensional tests of the scalar LMS curvature theorem. -/

open EVIPaper.Sec2 EVIPaper.Sec2.LMSCurvature Set Filter
open scoped Topology

namespace LMSCurvatureChecks

private noncomputable def kinkDensity (c : ℝ) : ℝ := max 0 (c - Real.sqrt c)

private theorem kink_auxiliary {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    Nfun 2 0 kinkDensity (ρ, γ) = max 0 (γ ^ 2 - ρ) := by
  change (ρ / γ) ^ 2 * max 0 (γ ^ 4 / ρ ^ 2 - Real.sqrt (γ ^ 4 / ρ ^ 2)) -
    0 / 2 * γ ^ 2 = _
  rw [zero_div, zero_mul, sub_zero, mul_max_of_nonneg _ _ (sq_nonneg _), mul_zero]
  have hs : Real.sqrt (γ ^ 4 / ρ ^ 2) = γ ^ 2 / ρ := by
    rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq hρ.le]
  rw [hs]
  congr 1
  field_simp [ne_of_gt hρ, ne_of_gt hγ]

private theorem kink_lms : LMSCondition 2 0 kinkDensity := by
  have hQ : Convex ℝ positiveQuadrant := (convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ))
  have hquad : ConvexOn ℝ positiveQuadrant (fun z : ℝ × ℝ ↦ z.2 ^ 2 - z.1) := by
    refine ⟨hQ, ?_⟩
    intro x hx y hy a b ha hb hab
    obtain rfl : b = 1 - a := by linarith
    change (a * x.2 + (1 - a) * y.2) ^ 2 - (a * x.1 + (1 - a) * y.1) ≤
      a * (x.2 ^ 2 - x.1) + (1 - a) * (y.2 ^ 2 - y.1)
    nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.2 - y.2))]
  constructor
  · exact ((convexOn_const (0 : ℝ) hQ).sup hquad).congr fun _ hz ↦
      (kink_auxiliary hz.1 hz.2).symm
  · intro γ hγ x hx y hy hxy
    change ((2 : ℝ) - 1) * Nfun 2 0 kinkDensity (y, γ) ≤
      ((2 : ℝ) - 1) * Nfun 2 0 kinkDensity (x, γ)
    rw [kink_auxiliary hx hγ, kink_auxiliary hy hγ, show (2 : ℝ) - 1 = 1 by norm_num,
      one_mul, one_mul]
    exact max_le_max_left _ (sub_le_sub_left hxy _)

/-- For the nonsmooth density `(c - √c)₊`, the scalar theorem gives a convex profile with a kink. -/
theorem kink_profile : ConvexOn ℝ (Ioi (-1 : ℝ)) (fun t ↦ max 0 (-t)) ∧
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ max 0 (-t)) 0 := by
  constructor
  · have h := convexOn_curve (by decide : 1 ≤ 2) kink_lms isOpen_Ioi (convex_Ioi (-1 : ℝ))
      (ρ := fun t ↦ 1 + t) (γ := fun _ ↦ 1) (v := fun _ ↦ 1) (w := fun _ ↦ 0)
      (A := fun _ ↦ 0) (B := fun _ ↦ 0)
      (fun t ht ↦ ⟨by change -1 < t at ht; linarith, zero_lt_one⟩)
      (fun t _ ↦ (hasDerivAt_id' t).const_add 1) (fun t _ ↦ hasDerivAt_const t 1)
      (fun t _ ↦ hasDerivAt_const t 1) (fun t _ ↦ hasDerivAt_const t 0)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ by norm_num)
    refine h.congr fun t ht ↦ ?_
    have hpos : 0 < 1 + t := by change -1 < t at ht; linarith
    change Nfun 2 0 kinkDensity (1 + t, 1) = max 0 (-t)
    rw [kink_auxiliary hpos zero_lt_one, one_pow, show 1 - (1 + t) = -t by ring]
  · intro hd
    apply not_differentiableAt_abs_zero
    have habs : (abs : ℝ → ℝ) = fun t ↦ 2 * max 0 (-t) + t := by
      funext t
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_left (neg_nonpos.mpr ht)]
        ring
      · rw [abs_of_nonpos ht, max_eq_right (neg_nonneg.mpr ht)]
        ring
    rw [habs]
    exact (hd.const_mul 2).add differentiableAt_id

/-- At the corner of the density the two-point bound includes equality of the arguments.
The same auxiliary convexity gives a nonnegative recession slope. -/
example {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    kinkDensity x ≤ (x / y) ^ (1 / 2 : ℝ) * kinkDensity y ∧ 0 ≤ slopeInf kinkDensity := by
  constructor
  · have h := energy_le_ratio_rpow (by decide : 1 ≤ 2) kink_lms.1 hx hxy
    norm_num at h ⊢
    exact h
  · exact LMSCurvature.slopeInf_nonneg (by decide : 1 ≤ 2) kink_lms.1

private theorem zero_lms_neg_two : LMSCondition 1 (-2) (fun _ : ℝ ↦ 0) := by
  have hN : Nfun 1 (-2) (fun _ : ℝ ↦ 0) = fun z ↦ z.2 ^ 2 := by
    funext z
    norm_num [Nfun]
  constructor
  · rw [hN]
    refine ⟨(convex_Ioi (0 : ℝ)).prod (convex_Ioi (0 : ℝ)), ?_⟩
    intro x hx y hy a b ha hb hab
    exact (convexOn_pow 2).2 hx.2.le hy.2.le ha hb hab
  · intro γ hγ x hx y hy hxy
    norm_num

/-- In dimension one the accelerations are nonzero and their ratios satisfy the equality in (7.3).
At `λ = -2` and `E = 0` the profile for this curve is the nonconstant square of the exponential. -/
theorem one_dimensional_equality :
    ConvexOn ℝ (Ioo (-(Real.pi / 2)) (Real.pi / 2))
      (fun t : ℝ ↦ Real.exp ((Real.sqrt 3)⁻¹ * t) ^ 2) := by
  let k := (Real.sqrt 3)⁻¹
  let γ := fun t : ℝ ↦ Real.exp (k * t)
  have hk : k * k = 1 / 3 := by
    dsimp [k]
    rw [← mul_inv, ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hγ (t : ℝ) : HasDerivAt γ (k * γ t) t := by
    rw [mul_comm k (γ t)]
    simpa only [γ, mul_one] using ((hasDerivAt_id' t).const_mul k).exp
  have hw (t : ℝ) : HasDerivAt (fun s ↦ k * γ s) (γ t / 3) t := by
    convert (hγ t).const_mul k using 1
    rw [← mul_assoc, hk]
    ring
  have hpos (t : ℝ) : 0 < γ t := Real.exp_pos _
  have h := convexOn_curve (by decide : 1 ≤ 1) zero_lms_neg_two isOpen_Ioo
    (convex_Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ρ := Real.cos) (γ := γ) (v := fun t ↦ -Real.sin t) (w := fun t ↦ k * γ t)
    (A := fun t ↦ -Real.cos t) (B := fun t ↦ γ t / 3)
    (fun t ht ↦ ⟨Real.cos_pos_of_mem_Ioo ht, hpos t⟩) (fun t _ ↦ Real.hasDerivAt_cos t)
    (fun t _ ↦ hγ t) (fun t _ ↦ (Real.hasDerivAt_sin t).neg) (fun t _ ↦ hw t)
    (fun t _ ↦ by have := hpos t; positivity) (fun t ht ↦ by
      simp only [ite_true, Nat.cast_one, one_pow, div_one]
      field_simp [(Real.cos_pos_of_mem_Ioo ht).ne', (hpos t).ne']
      ring)
  exact h.congr fun t _ ↦ by norm_num [Nfun, γ, k]

end LMSCurvatureChecks
