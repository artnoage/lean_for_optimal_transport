module

public import CurvatureSign.GraphCones.ApexMinimumJoint
public import CurvatureSign.GraphCones.TietzeNakajima

/-!
# The acute diameter bound for AGS joint comparison on graph cones

Formalizes Proposition *The acute diameter bound* (Section `s:link`): on any finite connected metric graph `Γ` (`FiniteMetricLink Γ` or
`ArclengthGraph Γ`) with `diam Γ ≤ π / 2`, every proper lower semicontinuous weakly geodesically
`λ`-convex energy `φ : PhysicalCone Γ → EReal` satisfies the AGS joint comparison
`JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w` for all `a, x, w ∈ dom φ`.

The proof avoids building an infinite covering tree:
1. Shift `ψ = shiftEnergy φ lam`, reducing `MSConvex φ lam` to `MSConvex ψ 0`.
2. Project `MSConvex ψ 0`-admissible spokes `γ_x` (`a → x`) and `γ_w` (`a → w`) onto unit-speed
   link geodesics `η_x, η_w` of lengths `L_x, L_w ≤ π / 2`.
3. Glue `η_x, η_w` along their longest common prefix `s_*` via `localIsometry_longest_prefix`
   to get a local isometry `ρ = joinedArc η_x η_w s_*` on `[-θ_x, θ_w] ⊆ [-π/2, π/2]`.
4. When `θ_x + θ_w < π`, lift the 3-segment spoke-and-branching-ray path into a closed locally
   convex half-plane epigraph `E ⊆ ℂ × ℝ`, straighten it with two applications of
   `convex_segment_slide` (Tietze–Nakajima), and combine with `cone_model_cat0_sector`.
5. When `θ_x + θ_w = π` (so `L_x = L_w = π / 2`, `s_* = 0`), cut the spokes inward by `s ∈ (0, 1)`,
   apply Step 4, and pass `s ↓ 0` via `shiftEnergy_lsc` to the radial apex chord `x → apex → w`,
   combining with `cone_model_cat0_apex`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone
open MetricFlows

variable {Γ : Type*} [MetricSpace Γ]

/-! ### Section 1: Cone-geodesic angular projection for acute-angle endpoints -/

omit [MetricSpace Γ] in
private theorem eq_apex_or_rayPoint' (y : PhysicalCone Γ) :
    y = apex ∨ ∃ (p : Γ) (r : ℝ), 0 < r ∧ y = rayPoint p r := by
  rcases y with ⟨_ | ⟨p, r⟩⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨p, r.1, r.2, ?_⟩
    simp only [rayPoint, unitLift, scale_positive r.2]
    change positive (p, r) = positive (p, ⟨r.1 * 1, _⟩)
    congr 1; apply Prod.ext
    · rfl
    · ext; exact (mul_one _).symm

omit [MetricSpace Γ] in
private theorem radius_rayPoint' (p : Γ) {r : ℝ} (hr : 0 ≤ r) :
    radius (rayPoint p r) = r := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [rayPoint]
  · simp [rayPoint, unitLift, scale_positive hpos]

private theorem polar_re_eq (z : ℂ) : ‖z‖ * cos z.arg = z.re :=
  (congrArg Complex.re (eq_polar_arg_norm z)).symm

private theorem polar_im_eq (z : ℂ) : ‖z‖ * sin z.arg = z.im :=
  (congrArg Complex.im (eq_polar_arg_norm z)).symm

private theorem arg_polar_Ioo {θ r : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) :
    (polar θ r).arg = θ := by
  have hpe : polar θ r = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    apply Complex.ext
    · simp only [polar, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero]
    · simp only [polar, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.exp_ofReal_mul_I_im, zero_mul, add_zero]
  rw [hpe, Complex.arg_real_mul _ hr, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

private theorem norm_polar_pos {θ r : ℝ} (hr : 0 ≤ r) : ‖polar θ r‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr, Complex.sq_norm, Complex.normSq_apply]
  simp only [polar]
  have hsc := sin_sq_add_cos_sq θ
  calc r * cos θ * (r * cos θ) + r * sin θ * (r * sin θ)
      = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) := by ring
    _ = r ^ 2 := by rw [hsc, mul_one]

/-- **Angular projection of an acute-angle cone geodesic:**
Given a cone geodesic `γ` from `rayPoint α r₀` to `rayPoint β r₁` (`r₀, r₁ > 0`) with
`0 < L := dist α β < π`, there exists a unit-speed link geodesic `η : [0, L] → Γ` from `α` to `β`
such that for every `t ∈ [0, 1]`, setting `z(t) = (1 - t) • polar 0 r₀ + t • polar L r₁`, we have
`‖z(t)‖ > 0`, `(z t).arg ∈ [0, L]`, and `γ t = rayPoint (η (z t).arg) ‖z t‖`. -/
theorem cone_geodesic_angular_projection {α β : Γ} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hpos : 0 < dist α β) (hlt : dist α β < π)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ (rayPoint α r₀) (rayPoint β r₁)) :
    let L := dist α β
    let z : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r₀ + t • polar L r₁
    ∃ η : ℝ → Γ, η 0 = α ∧ η L = β ∧
      (∀ u₁ ∈ Icc 0 L, ∀ u₂ ∈ Icc 0 L, dist (η u₁) (η u₂) = |u₁ - u₂|) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖z t‖ ∧ (z t).arg ∈ Icc 0 L ∧ γ t = rayPoint (η (z t).arg) ‖z t‖) := by
  intro L z
  have hsinL : 0 < sin L := sin_pos_of_pos_of_lt_pi hpos hlt
  have hcos_gt : -1 < cos L := by
    have := strictAntiOn_cos ⟨hpos.le, hlt.le⟩ ⟨pi_pos.le, le_rfl⟩ hlt
    rwa [cos_pi] at this
  -- Exact norm squared of `z t` and positivity
  have hz_sq : ∀ t : ℝ, ‖z t‖ ^ 2 =
      (1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 + 2 * (1 - t) * t * r₀ * r₁ * cos L := by
    intro t
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [z, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, polar, cos_zero, sin_zero,
      mul_one, mul_zero, zero_mul, sub_zero, add_zero]
    have hsc := sin_sq_add_cos_sq L
    calc ((1 - t) * r₀ + t * (r₁ * cos L)) * ((1 - t) * r₀ + t * (r₁ * cos L)) +
          (0 + t * (r₁ * sin L)) * (0 + t * (r₁ * sin L))
        = (1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 * (sin L ^ 2 + cos L ^ 2) +
          2 * (1 - t) * t * r₀ * r₁ * cos L := by ring
      _ = (1 - t) ^ 2 * r₀ ^ 2 + t ^ 2 * r₁ ^ 2 + 2 * (1 - t) * t * r₀ * r₁ * cos L := by
          rw [hsc, mul_one]
  have hz_pos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖z t‖ := by
    intro t ht
    have hpos_sq : 0 < ‖z t‖ ^ 2 := by
      rw [hz_sq t]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · nlinarith only [hr₀]
      rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · nlinarith only [hr₁]
      have hprod : 0 < 2 * (1 - t) * t * r₀ * r₁ := by
        have : 0 < 1 - t := sub_pos.mpr ht1; positivity
      have hgt : -2 * (1 - t) * t * r₀ * r₁ < 2 * (1 - t) * t * r₀ * r₁ * cos L := by
        nlinarith only [hprod, hcos_gt]
      nlinarith only [hgt, sq_nonneg ((1 - t) * r₀ - t * r₁)]
    exact norm_pos_iff.mpr (fun h0 ↦ by rw [h0, norm_zero, zero_pow two_ne_zero] at hpos_sq; exact lt_irrefl 0 hpos_sq)
  have hz_arg : ∀ t ∈ Icc (0 : ℝ) 1, (z t).arg ∈ Icc 0 L := by
    intro t ht
    have h0 : polar 0 r₀ ∈ closedSector L := by
      rw [closedSector, mem_ofPred_eq]; simp only [polar, cos_zero, sin_zero, mul_one, mul_zero]
      exact ⟨le_rfl, by nlinarith only [hr₀, hsinL]⟩
    have h1 : polar L r₁ ∈ closedSector L := by
      rw [closedSector, mem_ofPred_eq]; simp only [polar]
      exact ⟨by nlinarith only [hr₁, hsinL], by nlinarith only [hr₁]⟩
    exact arg_mem_of_mem_closedSector hpos
      ((convex_closedSector L) h0 h1 (sub_nonneg.mpr ht.2) ht.1 (by ring))
  -- Exact endpoint distance `dist (γ 0) (γ 1) = ‖polar 0 r₀ - polar L r₁‖`
  have hdist01 : dist (γ 0) (γ 1) = ‖z 0 - z 1‖ := by
    rw [hγ.2.1, hγ.2.2, ← sq_eq_sq₀ dist_nonneg (norm_nonneg _),
      dist_sq_rayPoint α β hr₀.le hr₁.le, min_eq_right hlt.le,
      Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    simp only [z, sub_zero, one_smul, zero_smul, add_zero, zero_add, sub_self, polar, cos_zero, sin_zero,
      mul_one, mul_zero]
    have hsc := sin_sq_add_cos_sq L
    calc r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * cos L
        = r₀ ^ 2 + r₁ ^ 2 * (sin L ^ 2 + cos L ^ 2) - 2 * r₀ * r₁ * cos L := by rw [hsc, mul_one]
      _ = (r₀ - r₁ * cos L) * (r₀ - r₁ * cos L) + (0 - r₁ * sin L) * (0 - r₁ * sin L) := by ring
  -- `radius (γ t) = ‖z t‖` from `radius_sq_on_segment`!
  have hrad : ∀ t ∈ Icc (0 : ℝ) 1, radius (γ t) = ‖z t‖ := by
    intro t ht
    rw [← sq_eq_sq₀ (radius_nonneg _) (norm_nonneg _), radius_sq_on_segment hγ.1 ht,
      hγ.2.1, hγ.2.2, radius_rayPoint' α hr₀.le, radius_rayPoint' β hr₁.le,
      ← hγ.2.1, ← hγ.2.2, hdist01, hz_sq t]
    have h01_sq : ‖z 0 - z 1‖ ^ 2 = r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * cos L := by
      rw [← hdist01, hγ.2.1, hγ.2.2, dist_sq_rayPoint α β hr₀.le hr₁.le, min_eq_right hlt.le]
    rw [h01_sq]; ring
  -- `dist (γ s) (γ t) = ‖z s - z t‖` for all `s, t ∈ [0, 1]`
  have hdist_st : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = ‖z s - z t‖ := by
    intro s hs t ht
    rw [hγ.1.dist_eq s hs t ht, hdist01]
    have hdiff : z s - z t = (t - s) • (z 0 - z 1) := by
      simp only [z, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]; module
    rw [hdiff, norm_smul, Real.norm_eq_abs]
  -- Extract direction `dir t` of `γ t` for every `t ∈ [0, 1]`
  have hdir_ex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ p : Γ, γ t = rayPoint p ‖z t‖ := by
    intro t ht
    rcases eq_apex_or_rayPoint' (γ t) with hap | ⟨p, r, hr, hpt⟩
    · exfalso; have := hrad t ht; rw [hap, radius_apex] at this; linarith only [this, hz_pos t ht]
    · have hr_eq : r = ‖z t‖ := by have := hrad t ht; rwa [hpt, radius_rayPoint' p hr.le] at this
      exact ⟨p, hr_eq ▸ hpt⟩
  let dir : ℝ → Γ := fun t ↦ if h : t ∈ Icc (0 : ℝ) 1 then Classical.choose (hdir_ex t h) else α
  have hdir_eq : ∀ t ∈ Icc (0 : ℝ) 1, γ t = rayPoint (dir t) ‖z t‖ := by
    intro t ht; simp only [dir, dite_eq_left ht]; exact Classical.choose_spec (hdir_ex t ht)
  -- `dist (dir s) (dir t) = |(z s).arg - (z t).arg|` for all `s, t ∈ [0, 1]`!
  have hdir_dist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      dist (dir s) (dir t) = |(z s).arg - (z t).arg| := by
    intro s hs t ht
    have hd := hdist_st s hs t ht
    have hsq_cone : dist (γ s) (γ t) ^ 2 =
        ‖z s‖ ^ 2 + ‖z t‖ ^ 2 - 2 * ‖z s‖ * ‖z t‖ * cos (min π (dist (dir s) (dir t))) := by
      rw [hdir_eq s hs, hdir_eq t ht, dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _)]
    have hsq_plane : ‖z s - z t‖ ^ 2 =
        ‖z s‖ ^ 2 + ‖z t‖ ^ 2 - 2 * ‖z s‖ * ‖z t‖ * cos ((z s).arg - (z t).arg) := by
      have hsre := polar_re_eq (z s); have hsim := polar_im_eq (z s)
      have htre := polar_re_eq (z t); have htim := polar_im_eq (z t)
      have hs2 : ‖z s‖ ^ 2 = (z s).re ^ 2 + (z s).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have ht2 : ‖z t‖ ^ 2 = (z t).re ^ 2 + (z t).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hst2 : ‖z s - z t‖ ^ 2 = ((z s).re - (z t).re) ^ 2 + ((z s).im - (z t).im) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      rw [cos_sub, hs2, ht2, hst2]
      have hcross : ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg) =
          (z s).re * (z t).re + (z s).im * (z t).im := by
        calc ‖z s‖ * ‖z t‖ * (cos (z s).arg * cos (z t).arg + sin (z s).arg * sin (z t).arg)
            = (‖z s‖ * cos (z s).arg) * (‖z t‖ * cos (z t).arg) +
              (‖z s‖ * sin (z s).arg) * (‖z t‖ * sin (z t).arg) := by ring
          _ = (z s).re * (z t).re + (z s).im * (z t).im := by rw [hsre, htre, hsim, htim]
      nlinarith only [hcross]
    have hcos_eq : cos (min π (dist (dir s) (dir t))) = cos |(z s).arg - (z t).arg| := by
      rw [cos_abs]
      have heq : 2 * ‖z s‖ * ‖z t‖ * cos (min π (dist (dir s) (dir t))) =
          2 * ‖z s‖ * ‖z t‖ * cos ((z s).arg - (z t).arg) := by
        have h2 : dist (γ s) (γ t) ^ 2 = ‖z s - z t‖ ^ 2 := congrArg (· ^ 2) hd
        linarith only [h2, hsq_cone, hsq_plane]
      exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero (hz_pos s hs).ne') (hz_pos t ht).ne') heq
    have habs_lt : |(z s).arg - (z t).arg| < π :=
      abs_lt.mpr ⟨by linarith only [(hz_arg s hs).1, (hz_arg t ht).2, hlt],
        by linarith only [(hz_arg s hs).2, (hz_arg t ht).1, hlt]⟩
    have hmin_eq : min π (dist (dir s) (dir t)) = |(z s).arg - (z t).arg| :=
      strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
        ⟨abs_nonneg _, habs_lt.le⟩ hcos_eq
    by_cases hleπ : dist (dir s) (dir t) ≤ π
    · rwa [min_eq_right hleπ] at hmin_eq
    · exfalso; rw [min_eq_left (le_of_not_ge hleπ)] at hmin_eq; linarith only [hmin_eq, habs_lt]
  -- Explicit inverse `t_of u = r₀ * sin u / (r₀ * sin u + r₁ * sin (L - u))` for `u ∈ [0, L]`!
  let t_of : ℝ → ℝ := fun u ↦ (r₀ * sin u) / (r₀ * sin u + r₁ * sin (L - u))
  have hden_pos : ∀ u ∈ Icc 0 L, 0 < r₀ * sin u + r₁ * sin (L - u) := by
    intro u hu
    have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hlt.le)
    have hslu : 0 ≤ sin (L - u) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2) (by linarith only [hu.1, hlt])
    rcases hu.1.eq_or_lt with rfl | hu0
    · rw [sin_zero, mul_zero, zero_add, sub_zero]; exact mul_pos hr₁ hsinL
    · have : 0 < sin u := sin_pos_of_pos_of_lt_pi hu0 (hu.2.trans_lt hlt)
      nlinarith only [hr₀, this, hr₁, hslu]
  have ht_of_mem : ∀ u ∈ Icc 0 L, t_of u ∈ Icc (0 : ℝ) 1 := by
    intro u hu
    have hsu : 0 ≤ sin u := sin_nonneg_of_nonneg_of_le_pi hu.1 (hu.2.trans hlt.le)
    have hslu : 0 ≤ sin (L - u) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu.2) (by linarith only [hu.1, hlt])
    exact ⟨div_nonneg (mul_nonneg hr₀.le hsu) (hden_pos u hu).le,
      (div_le_one (hden_pos u hu)).mpr (by nlinarith only [hr₁, hslu])⟩
  have harg_t_of : ∀ u ∈ Icc 0 L, (z (t_of u)).arg = u := by
    intro u hu
    have hd_pos := hden_pos u hu
    set R := r₀ * r₁ * sin L / (r₀ * sin u + r₁ * sin (L - u))
    have hR_pos : 0 < R := div_pos (mul_pos (mul_pos hr₀ hr₁) hsinL) hd_pos
    have hz_eq : z (t_of u) = polar u R := by
      have h1mt : 1 - t_of u = (r₁ * sin (L - u)) / (r₀ * sin u + r₁ * sin (L - u)) := by
        simp only [t_of]; field_simp [hd_pos.ne']; ring
      apply Complex.ext
      · simp only [z, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, polar, cos_zero, sin_zero, mul_one, mul_zero, zero_mul, sub_zero,
          h1mt, t_of, R]
        field_simp [hd_pos.ne']
        linarith only [sin_sub L u]
      · simp only [z, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, polar, cos_zero, sin_zero, mul_one, mul_zero, zero_mul,
          add_zero, zero_add, t_of, R]
        field_simp [hd_pos.ne']
    rw [hz_eq]
    exact arg_polar_Ioo hR_pos (by linarith only [hu.1, pi_pos]) (hu.2.trans hlt.le)
  have hdir0 : dir 0 = α := by
    have h0 := hdir_eq 0 ⟨le_rfl, zero_le_one⟩
    rw [hγ.2.1] at h0
    have hnorm0 : ‖z 0‖ = r₀ := by
      simp only [z, sub_zero, one_smul, zero_smul, add_zero]; exact norm_polar_pos hr₀.le
    rw [hnorm0] at h0
    have hsq := congrArg (fun p ↦ dist (rayPoint α r₀) p ^ 2) h0
    rw [dist_self, zero_pow two_ne_zero, dist_sq_rayPoint α (dir 0) hr₀.le hr₀.le] at hsq
    have hcos1 : cos (min π (dist α (dir 0))) = 1 := by
      have h2 : 0 < 2 * r₀ ^ 2 := by positivity
      have hfac : 2 * r₀ ^ 2 * (1 - cos (min π (dist α (dir 0)))) = 0 := by linarith only [hsq]
      linarith only [(mul_eq_zero.mp hfac).resolve_left h2.ne']
    have hmin0 : min π (dist α (dir 0)) = 0 :=
      strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩ ⟨le_rfl, pi_pos.le⟩
        (hcos1.trans cos_zero.symm)
    by_cases hleπ : dist α (dir 0) ≤ π
    · rw [min_eq_right hleπ] at hmin0; exact (dist_eq_zero.mp hmin0).symm
    · rw [min_eq_left (le_of_not_ge hleπ)] at hmin0; linarith only [hmin0, pi_pos]
  have hdir1 : dir 1 = β := by
    have h1 := hdir_eq 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ.2.2] at h1
    have hnorm1 : ‖z 1‖ = r₁ := by
      simp only [z, sub_self, zero_smul, one_smul, zero_add]; exact norm_polar_pos hr₁.le
    rw [hnorm1] at h1
    have hsq := congrArg (fun p ↦ dist (rayPoint β r₁) p ^ 2) h1
    rw [dist_self, zero_pow two_ne_zero, dist_sq_rayPoint β (dir 1) hr₁.le hr₁.le] at hsq
    have hcos1 : cos (min π (dist β (dir 1))) = 1 := by
      have h2 : 0 < 2 * r₁ ^ 2 := by positivity
      have hfac : 2 * r₁ ^ 2 * (1 - cos (min π (dist β (dir 1)))) = 0 := by linarith only [hsq]
      linarith only [(mul_eq_zero.mp hfac).resolve_left h2.ne']
    have hmin0 : min π (dist β (dir 1)) = 0 :=
      strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩ ⟨le_rfl, pi_pos.le⟩
        (hcos1.trans cos_zero.symm)
    by_cases hleπ : dist β (dir 1) ≤ π
    · rw [min_eq_right hleπ] at hmin0; exact (dist_eq_zero.mp hmin0).symm
    · rw [min_eq_left (le_of_not_ge hleπ)] at hmin0; linarith only [hmin0, pi_pos]
  refine ⟨fun u ↦ dir (t_of u), ?_, ?_, fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun t ht ↦ ?_⟩
  · have : t_of 0 = 0 := by simp [t_of]
    dsimp only; rw [this, hdir0]
  · have : t_of L = 1 := by simp [t_of, div_self (mul_pos hr₀ hsinL).ne']
    dsimp only; rw [this, hdir1]
  · rw [hdir_dist _ (ht_of_mem u₁ hu₁) _ (ht_of_mem u₂ hu₂), harg_t_of u₁ hu₁, harg_t_of u₂ hu₂]
  · refine ⟨hz_pos t ht, hz_arg t ht, ?_⟩
    have hdist0 : dist (dir (t_of (z t).arg)) (dir t) = 0 := by
      rw [hdir_dist _ (ht_of_mem _ (hz_arg t ht)) t ht, harg_t_of _ (hz_arg t ht), sub_self, abs_zero]
    dsimp only; rw [dist_eq_zero.mp hdist0]
    exact hdir_eq t ht

/-! ### Section 2: Half-plane sector geometry and closed locally convex epigraph -/

/-- Closed truncated planar sector `W(θ_x, θ_w, ε)` for `0 ≤ θ_x, θ_w ≤ π / 2` with
`0 < θ_x + θ_w < π` and bisector cutoff `ε > 0`. -/
def truncatedSector (θ_x θ_w ε : ℝ) : Set ℂ :=
  {z : ℂ |
    ε ≤ component ((θ_w - θ_x) / 2) z ∧
    0 ≤ z.re * sin θ_x + z.im * cos θ_x ∧
    0 ≤ z.re * sin θ_w - z.im * cos θ_w}

private theorem isClosed_truncatedSector (θ_x θ_w ε : ℝ) :
    IsClosed (truncatedSector θ_x θ_w ε) := by
  have hc1 : Continuous (fun z : ℂ ↦ component ((θ_w - θ_x) / 2) z) := by unfold component; fun_prop
  have hc2 : Continuous (fun z : ℂ ↦ z.re * sin θ_x + z.im * cos θ_x) := by fun_prop
  have hc3 : Continuous (fun z : ℂ ↦ z.re * sin θ_w - z.im * cos θ_w) := by fun_prop
  exact (isClosed_le continuous_const hc1).inter
    ((isClosed_le continuous_const hc2).inter (isClosed_le continuous_const hc3))

private theorem convex_truncatedSector (θ_x θ_w ε : ℝ) :
    Convex ℝ (truncatedSector θ_x θ_w ε) := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [truncatedSector, mem_ofPred_eq, component, Complex.add_re, Complex.add_im,
    Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero] at hz₁ hz₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left hz₁.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.1 hb
    have h3 : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
    linarith only [h1, h2, h3]
  · have h1 := mul_le_mul_of_nonneg_left hz₁.2.1 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.1 hb
    linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left hz₁.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hz₂.2.2 hb
    linarith only [h1, h2]

private theorem polar_mem_truncatedSector {θ_x θ_w ε α r : ℝ}
    (hpos : 0 < θ_x + θ_w) (hlt : θ_x + θ_w < π)
    (hα : α ∈ Icc (-θ_x) θ_w) (hr : 0 < r)
    (hε : ε ≤ r * cos ((θ_x + θ_w) / 2)) :
    polar α r ∈ truncatedSector θ_x θ_w ε := by
  refine ⟨?_, ?_, ?_⟩
  · rw [component_polar]
    have habs : |α - (θ_w - θ_x) / 2| ≤ (θ_x + θ_w) / 2 :=
      abs_le.mpr ⟨by linarith only [hα.1], by linarith only [hα.2]⟩
    have hcos_ge : cos ((θ_x + θ_w) / 2) ≤ cos (α - (θ_w - θ_x) / 2) := by
      rw [← cos_abs (α - (θ_w - θ_x) / 2)]
      exact antitoneOn_cos ⟨abs_nonneg _, habs.trans (by linarith only [hlt, pi_pos])⟩
        ⟨by linarith only [hpos], by linarith only [hlt, pi_pos]⟩ habs
    exact hε.trans (mul_le_mul_of_nonneg_left hcos_ge hr.le)
  · simp only [polar]
    have hsin : r * cos α * sin θ_x + r * sin α * cos θ_x = r * sin (α + θ_x) := by
      rw [sin_add]; ring
    rw [hsin]
    exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hα.1]) (by linarith only [hα.2, hlt]))
  · simp only [polar]
    have hsin : r * cos α * sin θ_w - r * sin α * cos θ_w = r * sin (θ_w - α) := by
      rw [sin_sub]; ring
    rw [hsin]
    exact mul_nonneg hr.le (sin_nonneg_of_nonneg_of_le_pi (by linarith only [hα.2]) (by linarith only [hα.1, hlt]))

private theorem mem_truncatedSector_props {θ_x θ_w ε : ℝ}
    (hθx0 : 0 ≤ θ_x) (hθx : θ_x ≤ π / 2) (hθw0 : 0 ≤ θ_w) (hθw : θ_w ≤ π / 2)
    (_hlt : θ_x + θ_w < π) (hε : 0 < ε) {z : ℂ} (hz : z ∈ truncatedSector θ_x θ_w ε) :
    ε ≤ ‖z‖ ∧ z ∈ Complex.slitPlane ∧ z.arg ∈ Icc (-θ_x) θ_w := by
  have hcomp_le : component ((θ_w - θ_x) / 2) z ≤ ‖z‖ := by
    have h := component_polar ((θ_w - θ_x) / 2) z.arg ‖z‖
    rw [← eq_polar_arg_norm z] at h
    rw [h]; exact mul_le_of_le_one_right (norm_nonneg z) (cos_le_one _)
  have hnorm : ε ≤ ‖z‖ := hz.1.trans hcomp_le
  have hz_pos : 0 < ‖z‖ := hε.trans_le hnorm
  have hcos_pos : 0 < cos (z.arg - (θ_w - θ_x) / 2) := by
    have h := component_polar ((θ_w - θ_x) / 2) z.arg ‖z‖
    rw [← eq_polar_arg_norm z] at h
    have hpos_mul : 0 < ‖z‖ * cos (z.arg - (θ_w - θ_x) / 2) := h ▸ hε.trans_le hz.1
    exact pos_of_mul_pos_right hpos_mul hz_pos.le
  -- `z.arg - (θ_w - θ_x) / 2 ∈ (-5π/4, 5π/4]` and `cos > 0` forces `z.arg - (θ_w - θ_x) / 2 ∈ (-π/2, π/2)`!
  set δ := z.arg - (θ_w - θ_x) / 2 with hδ_def
  have harg_range := Complex.neg_pi_lt_arg z
  have harg_le := Complex.arg_le_pi z
  have hψ_bound : |(θ_w - θ_x) / 2| ≤ π / 4 :=
    abs_le.mpr ⟨by linarith only [hθx, hθw0], by linarith only [hθw, hθx0]⟩
  have hδ_lt : |δ| < π / 2 := by
    by_contra hge
    push Not at hge
    have hle_32 : |δ| ≤ 3 * π / 2 := by
      have : |δ| ≤ π + π / 4 := abs_le.mpr ⟨by linarith only [hδ_def, harg_range, (abs_le.mp hψ_bound).2],
        by linarith only [hδ_def, harg_le, (abs_le.mp hψ_bound).1]⟩
      linarith only [this, pi_pos]
    have hcos_np : cos |δ| ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith only [hle_32])
    rw [cos_abs] at hcos_np
    linarith only [hcos_pos, hcos_np]
  have harg_hi : z.arg < π := by linarith only [hδ_def, (abs_lt.mp hδ_lt).2, (abs_le.mp hψ_bound).2, pi_pos]
  have hslit : z ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff_not_le_zero.mpr (by
      intro hle0
      have hne0 : z ≠ 0 := norm_pos_iff.mp hz_pos
      have hlt0 : z.re < 0 ∧ z.im = 0 := by
        rcases hle0 with ⟨hre, him⟩
        refine ⟨lt_of_le_of_ne hre (fun h0 ↦ hne0 (Complex.ext h0 him)), him⟩
      have harg_pi : z.arg = π := Complex.arg_eq_pi_iff.mpr hlt0
      linarith only [harg_pi, harg_hi])
  -- Check `-θ_x ≤ z.arg ≤ θ_w` via the two sine signs!
  have hsin1 : 0 ≤ sin (z.arg + θ_x) := by
    have hmul : ‖z‖ * sin (z.arg + θ_x) = z.re * sin θ_x + z.im * cos θ_x := by
      rw [sin_add, mul_add]
      have h1 : ‖z‖ * (sin z.arg * cos θ_x) = z.im * cos θ_x := by rw [← polar_im_eq z]; ring
      have h2 : ‖z‖ * (cos z.arg * sin θ_x) = z.re * sin θ_x := by rw [← polar_re_eq z]; ring
      linarith only [h1, h2]
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hz.2.1) hz_pos
  have hsin2 : 0 ≤ sin (θ_w - z.arg) := by
    have hmul : ‖z‖ * sin (θ_w - z.arg) = z.re * sin θ_w - z.im * cos θ_w := by
      rw [sin_sub, mul_sub]
      have h1 : ‖z‖ * (sin θ_w * cos z.arg) = z.re * sin θ_w := by rw [← polar_re_eq z]; ring
      have h2 : ‖z‖ * (cos θ_w * sin z.arg) = z.im * cos θ_w := by rw [← polar_im_eq z]; ring
      linarith only [h1, h2]
    exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hz.2.2) hz_pos
  have h1 : -θ_x ≤ z.arg := by
    by_contra hlt_x
    push Not at hlt_x
    have hneg_lo : -π < z.arg + θ_x := by
      linarith only [hδ_def, (abs_lt.mp hδ_lt).1, hθx0, hθw0, pi_pos]
    have hneg_sin : sin (z.arg + θ_x) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (show 0 < -(z.arg + θ_x) by linarith only [hlt_x])
        (by linarith only [hneg_lo])
      rwa [sin_neg, neg_pos] at this
    linarith only [hsin1, hneg_sin]
  have h2 : z.arg ≤ θ_w := by
    by_contra hgt_w
    push Not at hgt_w
    have hneg_lo : -π < θ_w - z.arg := by
      linarith only [hδ_def, (abs_lt.mp hδ_lt).2, hθx0, hθw0, pi_pos]
    have hneg_sin : sin (θ_w - z.arg) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (show 0 < -(θ_w - z.arg) by linarith only [hgt_w])
        (by linarith only [hneg_lo])
      rwa [sin_neg, neg_pos] at this
    linarith only [hsin2, hneg_sin]
  exact ⟨hnorm, hslit, h1, h2⟩

/-- **Core strict-angle Tietze–Nakajima step:**
Given a local isometry `ρ` on `[-θ_x, θ_w] ⊆ [-π/2, π/2]` with `0 < θ_x + θ_w < π`, a `NeverBot`,
`LowerSemicontinuous`, `MSConvex ψ 0` energy `ψ : PhysicalCone Γ → EReal`, and a 3-segment
polygonal chain `P₀ → Q₀ → Q₁ → P₁` in the half-plane epigraph of `ψ ∘ Π`, the straight model
chord `[P₀, P₁]` lies in the epigraph, so `ψ (rayPoint (ρ (z t).arg) ‖z t‖) ≤ (1 - t) h_x + t h_w`. -/
theorem acute_strict_sector_epigraph_convex (G : FiniteMetricLink Γ)
    {θ_x θ_w ε : ℝ} (hθx0 : 0 ≤ θ_x) (hθx : θ_x ≤ π / 2)
    (hθw0 : 0 ≤ θ_w) (hθw : θ_w ≤ π / 2)
    (hlt : θ_x + θ_w < π) (hε : 0 < ε)
    {ρ : ℝ → Γ}
    (hloc : ∀ u ∈ Icc (-θ_x) θ_w, ∃ ε₀ > 0,
      ∀ u₁ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε₀) (u + ε₀),
        ∀ u₂ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε₀) (u + ε₀), dist (ρ u₁) (ρ u₂) = |u₁ - u₂|)
    {ψ : PhysicalCone Γ → EReal}
    (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ) (hconv : MSConvex ψ 0)
    {P₀ Q₀ Q₁ P₁ : ℂ × ℝ}
    (hseg1 : ∀ p ∈ segment ℝ P₀ Q₀, p.1 ∈ truncatedSector θ_x θ_w ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal))
    (hseg2 : ∀ p ∈ segment ℝ Q₀ Q₁, p.1 ∈ truncatedSector θ_x θ_w ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal))
    (hseg3 : ∀ p ∈ segment ℝ Q₁ P₁, p.1 ∈ truncatedSector θ_x θ_w ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • P₀.1 + t • P₁.1
      ψ (rayPoint (ρ z.arg) ‖z‖) ≤ (((1 - t) * P₀.2 + t * P₁.2 : ℝ) : EReal) := by
  let proj : ℂ → PhysicalCone Γ := fun z ↦ rayPoint (ρ z.arg) ‖z‖
  let W := truncatedSector θ_x θ_w ε
  let E : Set (ℂ × ℝ) := {p | p.1 ∈ W ∧ ψ (proj p.1) ≤ (p.2 : EReal)}
  -- Continuity of `proj` on `W`
  have hcont_proj : ContinuousOn proj W := by
    intro z₀ hz₀
    have hp₀ := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε hz₀
    obtain ⟨ε₀, hε₀, hiso₀⟩ := hloc z₀.arg hp₀.2.2
    have hcont_arg : ContinuousAt Complex.arg z₀ := Complex.continuousAt_arg hp₀.2.1
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    obtain ⟨δ₁, hδ₁, harg_close⟩ := Metric.continuousAt_iff.mp hcont_arg
      (min ε₀ (η / (2 * (‖z₀‖ + 1)))) (lt_min hε₀ (div_pos hη (by linarith only [norm_nonneg z₀])))
    refine ⟨min δ₁ (η / 2), lt_min hδ₁ (half_pos hη), fun z hzW hdz ↦ ?_⟩
    have hp := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε hzW
    have hd1 : dist z z₀ < δ₁ := lt_of_lt_of_le hdz (min_le_left _ _)
    have hd2 : dist z z₀ < η / 2 := lt_of_lt_of_le hdz (min_le_right _ _)
    have ha_lt := harg_close hd1
    rw [Real.dist_eq] at ha_lt
    have ha_ε₀ : |z.arg - z₀.arg| < ε₀ := lt_of_lt_of_le ha_lt (min_le_left _ _)
    have ha_η : |z.arg - z₀.arg| < η / (2 * (‖z₀‖ + 1)) := lt_of_lt_of_le ha_lt (min_le_right _ _)
    have hdist_ρ : dist (ρ z.arg) (ρ z₀.arg) = |z.arg - z₀.arg| :=
      hiso₀ z.arg ⟨hp.2.2, by linarith only [(abs_lt.mp ha_ε₀).1], by linarith only [(abs_lt.mp ha_ε₀).2]⟩
        z₀.arg ⟨hp₀.2.2, by linarith only [hε₀], by linarith only [hε₀]⟩
    -- Triangle inequality in `PhysicalCone Γ` via `rayPoint (ρ z.arg) ‖z₀‖`
    have h1 : dist (rayPoint (ρ z.arg) ‖z‖) (rayPoint (ρ z.arg) ‖z₀‖) = |‖z‖ - ‖z₀‖| := by
      rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _),
        dist_self, min_eq_right pi_pos.le, cos_zero, sq_abs]; ring
    have hnorm_diff : |‖z‖ - ‖z₀‖| ≤ dist z z₀ := by
      rw [dist_eq_norm]; exact abs_norm_sub_norm_le z z₀
    have h2 : dist (rayPoint (ρ z.arg) ‖z₀‖) (rayPoint (ρ z₀.arg) ‖z₀‖) ≤ ‖z₀‖ * |z.arg - z₀.arg| := by
      have hsq := dist_sq_rayPoint (ρ z.arg) (ρ z₀.arg) (norm_nonneg z₀) (norm_nonneg z₀)
      rw [hdist_ρ] at hsq
      have h1m : 1 - cos (min π |z.arg - z₀.arg|) ≤ (min π |z.arg - z₀.arg|) ^ 2 / 2 := by
        have := Real.one_sub_sq_div_two_le_cos (x := min π |z.arg - z₀.arg|)
        linarith only [this]
      have hmin_sq : (min π |z.arg - z₀.arg|) ^ 2 ≤ |z.arg - z₀.arg| ^ 2 :=
        (sq_le_sq₀ (le_min pi_pos.le (abs_nonneg _)) (abs_nonneg _)).mpr (min_le_right _ _)
      have hsq_le : dist (rayPoint (ρ z.arg) ‖z₀‖) (rayPoint (ρ z₀.arg) ‖z₀‖) ^ 2 ≤
          (‖z₀‖ * |z.arg - z₀.arg|) ^ 2 := by
        rw [hsq]; nlinarith only [h1m, hmin_sq, sq_nonneg ‖z₀‖]
      exact (sq_le_sq₀ dist_nonneg (mul_nonneg (norm_nonneg z₀) (abs_nonneg _))).mp hsq_le
    have h2_lt : ‖z₀‖ * |z.arg - z₀.arg| < η / 2 := by
      have hden : 0 < 2 * (‖z₀‖ + 1) := by linarith only [norm_nonneg z₀]
      have hlt' : (‖z₀‖ + 1) * |z.arg - z₀.arg| < η / 2 := by
        have := (lt_div_iff₀ hden).mp ha_η; linarith only [this]
      nlinarith only [hlt', abs_nonneg (z.arg - z₀.arg)]
    calc dist (proj z) (proj z₀)
        ≤ dist (rayPoint (ρ z.arg) ‖z‖) (rayPoint (ρ z.arg) ‖z₀‖) +
          dist (rayPoint (ρ z.arg) ‖z₀‖) (rayPoint (ρ z₀.arg) ‖z₀‖) := dist_triangle _ _ _
      _ ≤ |‖z‖ - ‖z₀‖| + ‖z₀‖ * |z.arg - z₀.arg| := add_le_add h1.le h2
      _ < η := by linarith only [hnorm_diff, hd2, h2_lt]
  -- 1. `E` is CLOSED in `ℂ × ℝ`!
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]
    intro ⟨z₀, h₀⟩ hp₀
    by_cases hzW : z₀ ∈ W
    · have hgt : (h₀ : EReal) < ψ (proj z₀) := by
        by_contra hle; push Not at hle; exact hp₀ ⟨hzW, hle⟩
      obtain ⟨c, hc1, hc2⟩ := EReal.exists_between_coe_real hgt
      have hlt_c : (c : EReal) < ψ (proj z₀) := hc2
      have hopen_ψ := Metric.isOpen_iff.mp (hlsc.isOpen_preimage (c : EReal)) (proj z₀) hlt_c
      obtain ⟨δ_ψ, hδ_ψ, hball_ψ⟩ := hopen_ψ
      obtain ⟨δ_proj, hδ_proj, hmap_proj⟩ := Metric.continuousWithinAt_iff.mp (hcont_proj z₀ hzW) δ_ψ hδ_ψ
      have hc_gt : h₀ < c := EReal.coe_lt_coe_iff.mp hc1
      refine ⟨min δ_proj (c - h₀), lt_min hδ_proj (sub_pos.mpr hc_gt), fun ⟨z, h⟩ hdz ↦ ?_⟩
      intro ⟨hzW', hle'⟩
      have hdz1 : dist z z₀ < δ_proj := (le_max_left _ _).trans_lt (lt_of_lt_of_le hdz (min_le_left _ _))
      have hdh : |h - h₀| < c - h₀ := by
        simpa only [Real.dist_eq] using (le_max_right (dist z z₀) (dist h h₀)).trans_lt
          (lt_of_lt_of_le hdz (min_le_right _ _))
      have hproj_in : (c : EReal) < ψ (proj z) := hball_ψ (hmap_proj hzW' hdz1)
      have hh_lt : (h : EReal) < (c : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith only [(abs_lt.mp hdh).2])
      exact not_lt_of_ge hle' (hh_lt.trans hproj_in)
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isClosed_truncatedSector θ_x θ_w ε).isOpen_compl z₀ hzW
      refine ⟨r, hr, fun ⟨z, h⟩ hdz ⟨hzW', _⟩ ↦ ?_⟩
      exact hball ((le_max_left (dist z z₀) (dist h h₀)).trans_lt hdz) hzW'
  -- 2. `E` is LOCALLY CONVEX in `ℂ × ℝ`!
  have hE_loc : IsLocallyConvex E := by
    obtain ⟨δ_u, hδ_u_pos, hδ_u_lt, hvert, _⟩ := G.exists_short_unique_radius
    intro ⟨z₀, h₀⟩ ⟨hz₀W, _⟩
    have hp₀ := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε hz₀W
    obtain ⟨ε₀, hε₀, hiso₀⟩ := hloc z₀.arg hp₀.2.2
    set α_rad := min (ε₀ / 2) (δ_u / 4)
    have hα_pos : 0 < α_rad := lt_min (half_pos hε₀) (by linarith only [hδ_u_pos])
    obtain ⟨r_arg, hr_arg, harg_close⟩ :=
      Metric.continuousAt_iff.mp (Complex.continuousAt_arg hp₀.2.1) α_rad hα_pos
    set r := min r_arg (ε / 4)
    have hr_pos : 0 < r := lt_min hr_arg (by linarith only [hε])
    refine ⟨r, hr_pos, fun ⟨z₁, h₁⟩ h1 ⟨z₂, h₂⟩ h2 a b ha hb hab ↦ ?_⟩
    -- Convexity of `W` and `Metric.ball (z₀, h₀) r` handles the first & ball components
    have hW_comb : a • z₁ + b • z₂ ∈ W := convex_truncatedSector θ_x θ_w ε h1.1.1 h2.1.1 ha hb hab
    have hball_comb : a • (z₁, h₁) + b • (z₂, h₂) ∈ Metric.ball (z₀, h₀) r :=
      convex_ball (z₀, h₀) r h1.2 h2.2 ha hb hab
    refine ⟨⟨hW_comb, ?_⟩, hball_comb⟩
    -- Prove `ψ (proj (a • z₁ + b • z₂)) ≤ a * h₁ + b * h₂` via `cone_short_geodesic_unique`!
    have hp1 := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε h1.1.1
    have hp2 := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε h2.1.1
    have hz1_r : dist z₁ z₀ < r_arg :=
      (le_max_left (dist z₁ z₀) (dist h₁ h₀)).trans_lt (lt_of_lt_of_le h1.2 (min_le_left _ _))
    have hz2_r : dist z₂ z₀ < r_arg :=
      (le_max_left (dist z₂ z₀) (dist h₂ h₀)).trans_lt (lt_of_lt_of_le h2.2 (min_le_left _ _))
    have hz1_ε : dist z₁ z₀ < ε / 4 :=
      (le_max_left (dist z₁ z₀) (dist h₁ h₀)).trans_lt (lt_of_lt_of_le h1.2 (min_le_right _ _))
    have hz2_ε : dist z₂ z₀ < ε / 4 :=
      (le_max_left (dist z₂ z₀) (dist h₂ h₀)).trans_lt (lt_of_lt_of_le h2.2 (min_le_right _ _))
    have ha1_lt : |z₁.arg - z₀.arg| < α_rad := by simpa only [Real.dist_eq] using harg_close hz1_r
    have ha2_lt : |z₂.arg - z₀.arg| < α_rad := by simpa only [Real.dist_eq] using harg_close hz2_r
    have hα_le_ε : α_rad ≤ ε₀ / 2 := min_le_left _ _
    have hα_le_δ : α_rad ≤ δ_u / 4 := min_le_right _ _
    have h1_dom : proj z₁ ∈ dom ψ := lt_of_le_of_lt h1.1.2 (EReal.coe_lt_top _)
    have h2_dom : proj z₂ ∈ dom ψ := lt_of_le_of_lt h2.1.2 (EReal.coe_lt_top _)
    obtain ⟨γ, hγ, hγ_cv⟩ := hconv (proj z₁) h1_dom (proj z₂) h2_dom
    have hcv_b := hγ_cv (hγ.2.1.symm ▸ h1_dom) (hγ.2.2.symm ▸ h2_dom) b ⟨hb, by linarith only [ha, hab]⟩
    rw [hγ.2.1, hγ.2.2, show 1 - b = a by linarith only [hab]] at hcv_b
    simp only [zero_div, zero_mul, sub_zero] at hcv_b
    have hle_ab : (((a * (ψ (proj z₁)).toReal + b * (ψ (proj z₂)).toReal : ℝ) : EReal)) ≤
        ((a * h₁ + b * h₂ : ℝ) : EReal) := by
      rw [EReal.coe_le_coe_iff]
      have hψ1 : (ψ (proj z₁)).toReal ≤ h₁ := by
        have := h1.1.2
        rwa [← EReal.coe_toReal h1_dom.ne (hbot _), EReal.coe_le_coe_iff] at this
      have hψ2 : (ψ (proj z₂)).toReal ≤ h₂ := by
        have := h2.1.2
        rwa [← EReal.coe_toReal h2_dom.ne (hbot _), EReal.coe_le_coe_iff] at this
      nlinarith only [ha, hb, hψ1, hψ2]
    suffices hγb : γ b = proj (a • z₁ + b • z₂) by
      change ψ (proj (a • z₁ + b • z₂)) ≤ ((a * h₁ + b * h₂ : ℝ) : EReal)
      rw [← hγb]; exact hcv_b.trans hle_ab
    -- Identify `γ b = proj (a • z₁ + b • z₂)` (either same ray `z₁.arg = z₂.arg` or `cone_short_geodesic_unique`)!
    by_cases hsame : z₁.arg = z₂.arg
    · have hcomb_eq : a • z₁ + b • z₂ = polar z₁.arg (a * ‖z₁‖ + b * ‖z₂‖) := by
        conv_lhs => rw [eq_polar_arg_norm z₁, eq_polar_arg_norm z₂, ← hsame]
        apply Complex.ext <;>
          simp only [polar, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] <;>
          ring
      have hrad_pos : 0 < a * ‖z₁‖ + b * ‖z₂‖ := by
        have h1' := mul_le_mul_of_nonneg_left hp1.1 ha
        have h2' := mul_le_mul_of_nonneg_left hp2.1 hb
        have h3' : a * ε + b * ε = ε := by rw [← add_mul, hab, one_mul]
        linarith only [h1', h2', h3', hε]
      have hproj_comb : proj (a • z₁ + b • z₂) = rayPoint (ρ z₁.arg) (a * ‖z₁‖ + b * ‖z₂‖) := by
        dsimp only [proj]
        rw [hcomb_eq, arg_polar_Ioo hrad_pos (by linarith only [hp1.2.2.1, hθx, pi_pos])
          (by linarith only [hp1.2.2.2, hθw, pi_pos]), norm_polar_pos hrad_pos.le]
      have hray := cone_ray_geodesic_unique (hε.trans_le hp1.1) (hε.trans_le hp2.1)
        (by simpa only [proj, ← hsame] using hγ) b ⟨hb, by linarith only [ha, hab]⟩
      rw [show 1 - b = a by linarith only [hab]] at hray
      rw [hray, hproj_comb]
    · set a' := min z₁.arg z₂.arg
      set b' := max z₁.arg z₂.arg
      have ha'b' : a' < b' := by
        dsimp only [a', b']
        rcases lt_or_gt_of_ne hsame with h | h
        · rw [min_eq_left h.le, max_eq_right h.le]; exact h
        · rw [min_eq_right h.le, max_eq_left h.le]; exact h
      have hb'a'_lt : b' - a' < δ_u := by
        have hdiff : b' - a' = |z₁.arg - z₂.arg| := by
          dsimp only [a', b']
          rcases le_total z₁.arg z₂.arg with h | h
          · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
          · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
        rw [hdiff]
        have htri : |z₁.arg - z₂.arg| ≤ |z₁.arg - z₀.arg| + |z₂.arg - z₀.arg| := by
          simpa only [Real.dist_eq] using dist_triangle_right z₁.arg z₂.arg z₀.arg
        linarith only [htri, ha1_lt, ha2_lt, hα_le_δ, hδ_u_pos]
      have hsub_I : Icc a' b' ⊆ Icc (-θ_x) θ_w ∩ Ioo (z₀.arg - ε₀) (z₀.arg + ε₀) := by
        intro u hu
        refine ⟨⟨le_trans (le_min hp1.2.2.1 hp2.2.2.1) hu.1, hu.2.trans (max_le hp1.2.2.2 hp2.2.2.2)⟩,
          ?_, ?_⟩
        · have : z₀.arg - ε₀ < a' := lt_min (by linarith only [(abs_lt.mp ha1_lt).1, hα_le_ε, hε₀])
            (by linarith only [(abs_lt.mp ha2_lt).1, hα_le_ε, hε₀])
          linarith only [this, hu.1]
        · have : b' < z₀.arg + ε₀ := max_lt (by linarith only [(abs_lt.mp ha1_lt).2, hα_le_ε, hε₀])
            (by linarith only [(abs_lt.mp ha2_lt).2, hα_le_ε, hε₀])
          linarith only [this, hu.2]
      have hρ_iso : ∀ u₁ ∈ Icc a' b', ∀ u₂ ∈ Icc a' b', dist (ρ u₁) (ρ u₂) = |u₁ - u₂| :=
        fun u₁ hu₁ u₂ hu₂ ↦ hiso₀ u₁ (hsub_I hu₁) u₂ (hsub_I hu₂)
      have hclose_cone : dist (proj z₁) (proj z₂) < min ‖z₁‖ ‖z₂‖ / 2 := by
        have hdist_eq : dist (proj z₁) (proj z₂) = ‖z₁ - z₂‖ := by
          rw [← sq_eq_sq₀ dist_nonneg (norm_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) (norm_nonneg _),
            hρ_iso z₁.arg ⟨min_le_left _ _, le_max_left _ _⟩ z₂.arg ⟨min_le_right _ _, le_max_right _ _⟩]
          have hle_pi : |z₁.arg - z₂.arg| ≤ π := by
            have : b' - a' = |z₁.arg - z₂.arg| := by
              dsimp only [a', b']
              rcases le_total z₁.arg z₂.arg with h | h
              · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
              · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]
            linarith only [this, hb'a'_lt, hδ_u_lt, pi_pos]
          rw [min_eq_right hle_pi, cos_abs]
          have hsre := polar_re_eq z₁; have hsim := polar_im_eq z₁
          have htre := polar_re_eq z₂; have htim := polar_im_eq z₂
          have hs2 : ‖z₁‖ ^ 2 = z₁.re ^ 2 + z₁.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have ht2 : ‖z₂‖ ^ 2 = z₂.re ^ 2 + z₂.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
          have hst2 : ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
          rw [cos_sub, hs2, ht2, hst2]
          have hcross : ‖z₁‖ * ‖z₂‖ * (cos z₁.arg * cos z₂.arg + sin z₁.arg * sin z₂.arg) =
              z₁.re * z₂.re + z₁.im * z₂.im := by
            calc ‖z₁‖ * ‖z₂‖ * (cos z₁.arg * cos z₂.arg + sin z₁.arg * sin z₂.arg)
                = (‖z₁‖ * cos z₁.arg) * (‖z₂‖ * cos z₂.arg) + (‖z₁‖ * sin z₁.arg) * (‖z₂‖ * sin z₂.arg) := by ring
              _ = z₁.re * z₂.re + z₁.im * z₂.im := by rw [hsre, htre, hsim, htim]
          nlinarith only [hcross]
        rw [hdist_eq]
        have htri : ‖z₁ - z₂‖ < ε / 2 := by
          have := dist_triangle_right z₁ z₂ z₀
          rw [dist_eq_norm] at this
          linarith only [this, hz1_ε, hz2_ε]
        have hmin_ge : ε / 2 ≤ min ‖z₁‖ ‖z₂‖ / 2 := by
          have : ε ≤ min ‖z₁‖ ‖z₂‖ := le_min hp1.1 hp2.1
          linarith only [this]
        exact htri.trans_le hmin_ge
      have huniq := cone_short_geodesic_unique G hδ_u_lt hvert ha'b' hb'a'_lt hρ_iso
        ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩
        (hε.trans_le hp1.1) (hε.trans_le hp2.1) hclose_cone hγ b ⟨hb, by linarith only [ha, hab]⟩
      dsimp only at huniq
      rw [show 1 - b = a by linarith only [hab]] at huniq
      -- Relate `w := a • polar (z₁.arg - a') ‖z₁‖ + b • polar (z₂.arg - a') ‖z₂‖` to `z_c := a • z₁ + b • z₂`!
      set w : ℂ := a • polar (z₁.arg - a') ‖z₁‖ + b • polar (z₂.arg - a') ‖z₂‖
      set z_c : ℂ := a • z₁ + b • z₂
      have hrot : z_c = w * Complex.exp ((a' : ℂ) * Complex.I) := by
        have h1_rot : z₁ = polar (z₁.arg - a') ‖z₁‖ * Complex.exp ((a' : ℂ) * Complex.I) := by
          conv_lhs => rw [eq_polar_arg_norm z₁, show z₁.arg = (z₁.arg - a') + a' by ring]
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_add]
            ring
          · simp only [polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_add]
            ring
        have h2_rot : z₂ = polar (z₂.arg - a') ‖z₂‖ * Complex.exp ((a' : ℂ) * Complex.I) := by
          conv_lhs => rw [eq_polar_arg_norm z₂, show z₂.arg = (z₂.arg - a') + a' by ring]
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_add]
            ring
          · simp only [polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_add]
            ring
        simp only [z_c, w]
        conv_lhs => rw [h1_rot, h2_rot]
        simp only [Complex.real_smul]; ring
      have hnorm_eq : ‖w‖ = ‖z_c‖ := by
        rw [hrot, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hpc := mem_truncatedSector_props hθx0 hθx hθw0 hθw hlt hε hW_comb
      have hw_pos : 0 < ‖w‖ := by rw [hnorm_eq]; exact hε.trans_le hpc.1
      have hw_arg : w.arg ∈ Icc 0 (b' - a') := by
        have hba_lt_pi : b' - a' < π := by linarith only [hb'a'_lt, hδ_u_lt, pi_pos]
        have hmem1 : polar (z₁.arg - a') ‖z₁‖ ∈ closedSector (b' - a') :=
          polar_mem_closedSector hba_lt_pi.le (norm_nonneg _)
            ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_sub_right (le_max_left _ _) a'⟩
        have hmem2 : polar (z₂.arg - a') ‖z₂‖ ∈ closedSector (b' - a') :=
          polar_mem_closedSector hba_lt_pi.le (norm_nonneg _)
            ⟨sub_nonneg.mpr (min_le_right _ _), sub_le_sub_right (le_max_right _ _) a'⟩
        exact arg_mem_of_mem_closedSector (sub_pos.mpr ha'b')
          ((convex_closedSector (b' - a')) hmem1 hmem2 ha hb hab)
      have harg_eq : a' + w.arg = z_c.arg := by
        have hzc_polar : z_c = polar (a' + w.arg) ‖w‖ := by
          rw [hrot]; conv_lhs => rw [eq_polar_arg_norm w]
          apply Complex.ext
          · simp only [polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_add]
            ring
          · simp only [polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_add]
            ring
        have hsum_mem : a' + w.arg ∈ Icc a' b' := ⟨by linarith only [hw_arg.1], by linarith only [hw_arg.2]⟩
        have hsum_Ioo : -π < a' + w.arg ∧ a' + w.arg ≤ π := by
          have hm := (hsub_I hsum_mem).1
          exact ⟨by linarith only [hm.1, hθx, pi_pos], by linarith only [hm.2, hθw, pi_pos]⟩
        rw [hzc_polar, arg_polar_Ioo hw_pos hsum_Ioo.1 hsum_Ioo.2]
      rw [huniq, harg_eq, hnorm_eq]
  -- 3. Apply Tietze–Nakajima (`convex_segment_slide`) twice!
  have h01 : segment ℝ P₀ Q₁ ⊆ E := convex_segment_slide hE_closed hE_loc hseg1 hseg2
  have h03 : segment ℝ P₀ P₁ ⊆ E := convex_segment_slide hE_closed hE_loc h01 hseg3
  intro t ht
  have hmem : (1 - t) • P₀ + t • P₁ ∈ segment ℝ P₀ P₁ :=
    ⟨1 - t, t, sub_nonneg.mpr ht.2, ht.1, sub_add_cancel _ _, rfl⟩
  have hE := (h03 hmem).2
  simpa only [proj, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] using hE

/-! ### Section 3: Acute-diameter joint comparison (`diam Γ ≤ π / 2`) -/

private theorem cross_angle_exists {r_a L r_β s : ℝ} (hra : 0 < r_a)
    (hL0 : 0 ≤ L) (hLπ : L < π) (hrβ : 0 < r_β) (hs : s ∈ Icc 0 L) :
    ∃ t_s ∈ Icc (0 : ℝ) 1, ((1 - t_s) • polar 0 r_a + t_s • polar L r_β).arg = s := by
  rcases hL0.eq_or_lt with rfl | hLpos
  · have hs0' : s = 0 := le_antisymm hs.2 hs.1
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [sub_zero, one_smul, zero_smul, add_zero, hs0',
      arg_polar_Ioo hra (by linarith only [pi_pos]) pi_pos.le]
  · have hsinL : 0 < sin L := sin_pos_of_pos_of_lt_pi hLpos hLπ
    have hsu : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs.1 (hs.2.trans hLπ.le)
    have hsls : 0 ≤ sin (L - s) := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2) (by linarith only [hs.1, hLπ])
    have hden : 0 < r_a * sin s + r_β * sin (L - s) := by
      rcases hs.1.eq_or_lt with rfl | hs_pos
      · rw [sin_zero, mul_zero, zero_add, sub_zero]; exact mul_pos hrβ hsinL
      · have : 0 < sin s := sin_pos_of_pos_of_lt_pi hs_pos (hs.2.trans_lt hLπ)
        nlinarith only [hra, this, hrβ, hsls]
    set t_s := (r_a * sin s) / (r_a * sin s + r_β * sin (L - s))
    refine ⟨t_s, ⟨div_nonneg (mul_nonneg hra.le hsu) hden.le,
      (div_le_one hden).mpr (by nlinarith only [hrβ, hsls])⟩, ?_⟩
    set R := r_a * r_β * sin L / (r_a * sin s + r_β * sin (L - s))
    have hR : 0 < R := div_pos (mul_pos (mul_pos hra hrβ) hsinL) hden
    have h1mt : 1 - t_s = (r_β * sin (L - s)) / (r_a * sin s + r_β * sin (L - s)) := by
      simp only [t_s]; field_simp [hden.ne']; ring
    have heq : (1 - t_s) • polar 0 r_a + t_s • polar L r_β = polar s R := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, polar, cos_zero, sin_zero, mul_one, mul_zero, zero_mul, sub_zero,
          h1mt, t_s, R]
        field_simp [hden.ne']
        linarith only [sin_sub L s]
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, polar, cos_zero, sin_zero, mul_one, mul_zero, zero_mul,
          add_zero, zero_add, t_s, R]
        field_simp [hden.ne']
    rw [heq]; exact arg_polar_Ioo hR (by linarith only [hs.1, pi_pos]) (hs.2.trans hLπ.le)

/-- Helper lifting any strict-angle pair of spoke cut points `(c_x, c_w)` above `s_star` into the
truncated sector epigraph and applying `acute_strict_sector_epigraph_convex`. -/
private theorem acute_strict_chord (G : FiniteMetricLink Γ)
    {ψ : PhysicalCone Γ → EReal}
    (hψ_bot : NeverBot ψ) (hψ_lsc : LowerSemicontinuous ψ) (hψ_conv : MSConvex ψ 0)
    {r_a r_x r_w L_x L_w s_star ha_val hx_val hw_val : ℝ}
    (hra : 0 < r_a) (hrx : 0 < r_x) (hrw : 0 < r_w)
    (hLx_le : L_x ≤ π / 2) (hLw_le : L_w ≤ π / 2)
    (hs0 : 0 ≤ s_star) (hs_Lx : s_star ≤ L_x) (hs_Lw : s_star ≤ L_w)
    {η_x η_w : ℝ → Γ} (hs_agree : ∀ u ∈ Icc 0 s_star, η_x u = η_w u)
    (hρ_loc : ∀ u ∈ Icc (-(L_x - s_star)) (L_w - s_star), ∃ ε₀ > 0,
      ∀ u₁ ∈ Icc (-(L_x - s_star)) (L_w - s_star) ∩ Ioo (u - ε₀) (u + ε₀),
        ∀ u₂ ∈ Icc (-(L_x - s_star)) (L_w - s_star) ∩ Ioo (u - ε₀) (u + ε₀),
          dist (joinedArc η_x η_w s_star u₁) (joinedArc η_x η_w s_star u₂) = |u₁ - u₂|)
    {γ_x γ_w : ℝ → PhysicalCone Γ}
    (hγx_proj : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • polar 0 r_a + t • polar L_x r_x
      0 < ‖z‖ ∧ z.arg ∈ Icc 0 L_x ∧ γ_x t = rayPoint (η_x z.arg) ‖z‖)
    (hγw_proj : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • polar 0 r_a + t • polar L_w r_w
      0 < ‖z‖ ∧ z.arg ∈ Icc 0 L_w ∧ γ_w t = rayPoint (η_w z.arg) ‖z‖)
    (hγx_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ_x t) ≤ (((1 - t) * ha_val + t * hx_val : ℝ) : EReal))
    (hγw_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ_w t) ≤ (((1 - t) * ha_val + t * hw_val : ℝ) : EReal))
    {c_x c_w : ℝ} (hcx : c_x ∈ Icc (0 : ℝ) 1) (hcw : c_w ∈ Icc (0 : ℝ) 1)
    (hux_ge : s_star ≤ ((1 - c_x) • polar 0 r_a + c_x • polar L_x r_x).arg)
    (huw_ge : s_star ≤ ((1 - c_w) • polar 0 r_a + c_w • polar L_w r_w).arg)
    (hpos_c : 0 < (((1 - c_x) • polar 0 r_a + c_x • polar L_x r_x).arg - s_star) +
      (((1 - c_w) • polar 0 r_a + c_w • polar L_w r_w).arg - s_star))
    (hlt_c : (((1 - c_x) • polar 0 r_a + c_x • polar L_x r_x).arg - s_star) +
      (((1 - c_w) • polar 0 r_a + c_w • polar L_w r_w).arg - s_star) < π) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      let z_x := fun s : ℝ ↦ (1 - s) • polar 0 r_a + s • polar L_x r_x
      let z_w := fun s : ℝ ↦ (1 - s) • polar 0 r_a + s • polar L_w r_w
      let z_c := (1 - t) • polar (-((z_x c_x).arg - s_star)) ‖z_x c_x‖ +
        t • polar ((z_w c_w).arg - s_star) ‖z_w c_w‖
      ψ (rayPoint (joinedArc η_x η_w s_star z_c.arg) ‖z_c‖) ≤
        (((1 - t) * ((1 - c_x) * ha_val + c_x * hx_val) +
          t * ((1 - c_w) * ha_val + c_w * hw_val) : ℝ) : EReal) := by
  let ρ := joinedArc η_x η_w s_star
  let z_x : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_a + t • polar L_x r_x
  let z_w : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_a + t • polar L_w r_w
  set θ_x := L_x - s_star
  set θ_w := L_w - s_star
  set θ_x' := (z_x c_x).arg - s_star
  set θ_w' := (z_w c_w).arg - s_star
  have hθx'0 : 0 ≤ θ_x' := sub_nonneg.mpr hux_ge
  have hθw'0 : 0 ≤ θ_w' := sub_nonneg.mpr huw_ge
  have hux_le : (z_x c_x).arg ≤ L_x := (hγx_proj c_x hcx).2.1.2
  have huw_le : (z_w c_w).arg ≤ L_w := (hγw_proj c_w hcw).2.1.2
  have hθx'_le : θ_x' ≤ θ_x := by linarith only [hux_le]
  have hθw'_le : θ_w' ≤ θ_w := by linarith only [huw_le]
  have hθx'_half : θ_x' ≤ π / 2 := by linarith only [hθx'_le, hLx_le, hs0]
  have hθw'_half : θ_w' ≤ π / 2 := by linarith only [hθw'_le, hLw_le, hs0]
  have hr_cx : 0 < ‖z_x c_x‖ := (hγx_proj c_x hcx).1
  have hr_cw : 0 < ‖z_w c_w‖ := (hγw_proj c_w hcw).1
  obtain ⟨t_xs, ht_xs_mem, ht_xs_arg⟩ :=
    cross_angle_exists hra (hs0.trans hs_Lx) (hLx_le.trans_lt (by linarith only [pi_pos])) hrx ⟨hs0, hs_Lx⟩
  obtain ⟨t_ws, ht_ws_mem, ht_ws_arg⟩ :=
    cross_angle_exists hra (hs0.trans hs_Lw) (hLw_le.trans_lt (by linarith only [pi_pos])) hrw ⟨hs0, hs_Lw⟩
  have hr_xs : 0 < ‖z_x t_xs‖ := (hγx_proj t_xs ht_xs_mem).1
  have hr_ws : 0 < ‖z_w t_ws‖ := (hγw_proj t_ws ht_ws_mem).1
  have hcos_half : 0 < cos ((θ_x' + θ_w') / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith only [hpos_c, pi_pos], by linarith only [hlt_c]⟩
  set r_min := min (min ‖z_x c_x‖ ‖z_w c_w‖) (min ‖z_x t_xs‖ ‖z_w t_ws‖)
  have hr_min : 0 < r_min := lt_min (lt_min hr_cx hr_cw) (lt_min hr_xs hr_ws)
  set ε := (r_min / 2) * cos ((θ_x' + θ_w') / 2)
  have hε : 0 < ε := mul_pos (half_pos hr_min) hcos_half
  let P₀ : ℂ × ℝ := (polar (-θ_x') ‖z_x c_x‖, (1 - c_x) * ha_val + c_x * hx_val)
  let Q₀ : ℂ × ℝ := (polar 0 ‖z_x t_xs‖, (1 - t_xs) * ha_val + t_xs * hx_val)
  let Q₁ : ℂ × ℝ := (polar 0 ‖z_w t_ws‖, (1 - t_ws) * ha_val + t_ws * hw_val)
  let P₁ : ℂ × ℝ := (polar θ_w' ‖z_w c_w‖, (1 - c_w) * ha_val + c_w * hw_val)
  have hε_le : ∀ {r : ℝ}, r_min ≤ r → ε ≤ r * cos ((θ_x' + θ_w') / 2) := fun hr ↦
    mul_le_mul_of_nonneg_right (by linarith only [hr, hr_min]) hcos_half.le
  have hP₀_W : P₀.1 ∈ truncatedSector θ_x' θ_w' ε :=
    polar_mem_truncatedSector hpos_c hlt_c ⟨le_rfl, by linarith only [hpos_c]⟩ hr_cx
      (hε_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hQ₀_W : Q₀.1 ∈ truncatedSector θ_x' θ_w' ε :=
    polar_mem_truncatedSector hpos_c hlt_c ⟨by linarith only [hθx'0], hθw'0⟩ hr_xs
      (hε_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hQ₁_W : Q₁.1 ∈ truncatedSector θ_x' θ_w' ε :=
    polar_mem_truncatedSector hpos_c hlt_c ⟨by linarith only [hθx'0], hθw'0⟩ hr_ws
      (hε_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hP₁_W : P₁.1 ∈ truncatedSector θ_x' θ_w' ε :=
    polar_mem_truncatedSector hpos_c hlt_c ⟨by linarith only [hpos_c], le_rfl⟩ hr_cw
      (hε_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hloc' : ∀ u ∈ Icc (-θ_x') θ_w', ∃ ε₀ > 0,
      ∀ u₁ ∈ Icc (-θ_x') θ_w' ∩ Ioo (u - ε₀) (u + ε₀),
        ∀ u₂ ∈ Icc (-θ_x') θ_w' ∩ Ioo (u - ε₀) (u + ε₀), dist (ρ u₁) (ρ u₂) = |u₁ - u₂| := by
    intro u hu
    obtain ⟨ε₀, hε₀, hiso⟩ := hρ_loc u ⟨by linarith only [hu.1, hθx'_le], hu.2.trans hθw'_le⟩
    exact ⟨ε₀, hε₀, fun u₁ hu₁ u₂ hu₂ ↦ hiso u₁ ⟨⟨by linarith only [hu₁.1.1, hθx'_le],
      hu₁.1.2.trans hθw'_le⟩, hu₁.2⟩ u₂ ⟨⟨by linarith only [hu₂.1.1, hθx'_le],
      hu₂.1.2.trans hθw'_le⟩, hu₂.2⟩⟩
  have hseg1 : ∀ p ∈ segment ℝ P₀ Q₀,
      p.1 ∈ truncatedSector θ_x' θ_w' ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal) := by
    rintro ⟨z, h⟩ ⟨a, b, ha, hb, hab, heq⟩
    have hz_eq : z = a • P₀.1 + b • Q₀.1 := congrArg Prod.fst heq.symm
    have hh_eq : h = a * P₀.2 + b * Q₀.2 := congrArg Prod.snd heq.symm
    have hzW : z ∈ truncatedSector θ_x' θ_w' ε :=
      hz_eq ▸ convex_truncatedSector θ_x' θ_w' ε hP₀_W hQ₀_W ha hb hab
    refine ⟨hzW, ?_⟩
    set τ := a * c_x + b * t_xs
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith only [ha, hb, hcx.1, ht_xs_mem.1],
      by nlinarith only [ha, hb, hab, hcx.2, ht_xs_mem.2]⟩
    have hzx_comb : z_x τ = a • z_x c_x + b • z_x t_xs := by
      have h1m : 1 - τ = a * (1 - c_x) + b * (1 - t_xs) := by
        calc 1 - τ = (a + b) - (a * c_x + b * t_xs) := by rw [hab]
          _ = a * (1 - c_x) + b * (1 - t_xs) := by ring
      apply Complex.ext <;>
        (simp only [z_x, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero];
         rw [h1m]; ring)
    have hconj_eq : z = star (z_x τ) * Complex.exp ((s_star : ℂ) * Complex.I) := by
      have hc1 : P₀.1 = star (z_x c_x) * Complex.exp ((s_star : ℂ) * Complex.I) := by
        conv_rhs => rw [eq_polar_arg_norm (z_x c_x)]
        apply Complex.ext
        · simp only [P₀, polar, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            show -θ_x' = s_star - (z_x c_x).arg by ring, cos_sub]; ring
        · simp only [P₀, polar, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            show -θ_x' = s_star - (z_x c_x).arg by ring, sin_sub]; ring
      have hc2 : Q₀.1 = star (z_x t_xs) * Complex.exp ((s_star : ℂ) * Complex.I) := by
        conv_rhs => rw [eq_polar_arg_norm (z_x t_xs)]
        rw [ht_xs_arg]
        apply Complex.ext
        · simp only [Q₀, polar, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_zero, mul_one]
          have hsc := sin_sq_add_cos_sq s_star
          calc ‖z_x t_xs‖ = ‖z_x t_xs‖ * (sin s_star ^ 2 + cos s_star ^ 2) := by rw [hsc, mul_one]
            _ = ‖z_x t_xs‖ * cos s_star * cos s_star - -(‖z_x t_xs‖ * sin s_star) * sin s_star := by ring
        · simp only [Q₀, polar, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_zero, mul_zero]; ring
      rw [hz_eq, hzx_comb, star_add, star_smul, star_smul, hc1, hc2]
      simp only [Complex.real_smul, star_trivial]; ring
    have hnorm_eq : ‖z‖ = ‖z_x τ‖ := by
      rw [hconj_eq, norm_mul, norm_star, Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg_eq : z.arg = s_star - (z_x τ).arg := by
      have hp_polar : z = polar (s_star - (z_x τ).arg) ‖z_x τ‖ := by
        rw [hconj_eq]; conv_lhs => rw [eq_polar_arg_norm (z_x τ)]
        apply Complex.ext
        · simp only [polar, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_sub]; ring
        · simp only [polar, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, sin_sub]; ring
      have hτ_arg := (hγx_proj τ hτ_mem).2.1
      rw [hp_polar, arg_polar_Ioo (hγx_proj τ hτ_mem).1
        (by linarith only [hτ_arg.2, hLx_le, hs0, pi_pos])
        (by linarith only [hτ_arg.1, hs_Lx, hLx_le, pi_pos])]
    have harg_np : z.arg ≤ 0 := by
      have hz_props := mem_truncatedSector_props hθx'0 hθx'_half hθw'0 hθw'_half hlt_c hε hzW
      have him_np : z.im ≤ 0 := by
        rw [hz_eq]
        simp only [P₀, Q₀, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, polar, sin_zero, mul_zero, zero_mul, add_zero, sin_neg]
        have hsin_nn : 0 ≤ sin θ_x' :=
          sin_nonneg_of_nonneg_of_le_pi hθx'0 (hθx'_half.trans (by linarith only [pi_pos]))
        have : 0 ≤ a * (‖z_x c_x‖ * sin θ_x') := mul_nonneg ha (mul_nonneg hr_cx.le hsin_nn)
        linarith only [this]
      by_contra hpos_a
      push Not at hpos_a
      have hsin_p : 0 < sin z.arg := sin_pos_of_pos_of_lt_pi hpos_a
        (hz_props.2.2.2.trans_lt (by linarith only [hθw'_half, pi_pos]))
      have him_p : 0 < z.im := by rw [← polar_im_eq z]; exact mul_pos (hε.trans_le hz_props.1) hsin_p
      linarith only [him_np, him_p]
    have hpt_eq : rayPoint (ρ z.arg) ‖z‖ = γ_x τ := by
      rw [(hγx_proj τ hτ_mem).2.2, hnorm_eq]
      congr 1
      dsimp only [ρ, joinedArc]
      rw [ite_eq_left harg_np, harg_eq, sub_sub_cancel]
    have hh_comb : h = (1 - τ) * ha_val + τ * hx_val := by
      rw [hh_eq]; simp only [P₀, Q₀, τ]
      calc a * ((1 - c_x) * ha_val + c_x * hx_val) + b * ((1 - t_xs) * ha_val + t_xs * hx_val)
          = ((a + b) - (a * c_x + b * t_xs)) * ha_val + (a * c_x + b * t_xs) * hx_val := by ring
        _ = (1 - (a * c_x + b * t_xs)) * ha_val + (a * c_x + b * t_xs) * hx_val := by rw [hab]
    rw [hpt_eq, hh_comb]
    exact hγx_le τ hτ_mem
  have hseg2 : ∀ p ∈ segment ℝ Q₀ Q₁,
      p.1 ∈ truncatedSector θ_x' θ_w' ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal) := by
    rintro ⟨z, h⟩ ⟨a, b, ha, hb, hab, heq⟩
    have hz_eq : z = a • Q₀.1 + b • Q₁.1 := congrArg Prod.fst heq.symm
    have hh_eq : h = a * Q₀.2 + b * Q₁.2 := congrArg Prod.snd heq.symm
    have hzW : z ∈ truncatedSector θ_x' θ_w' ε :=
      hz_eq ▸ convex_truncatedSector θ_x' θ_w' ε hQ₀_W hQ₁_W ha hb hab
    refine ⟨hzW, ?_⟩
    have hrad_pos : 0 < a * ‖z_x t_xs‖ + b * ‖z_w t_ws‖ := by
      rcases ha.eq_or_lt with rfl | ha_pos
      · have hb1 : b = 1 := by linarith only [hab]
        rw [hb1, zero_mul, zero_add, one_mul]; exact hr_ws
      · nlinarith only [ha_pos, hb, hr_xs, hr_ws]
    have hz_polar : z = polar 0 (a * ‖z_x t_xs‖ + b * ‖z_w t_ws‖) := by
      rw [hz_eq]; apply Complex.ext <;>
        simp only [Q₀, Q₁, polar, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, cos_zero, sin_zero, mul_one,
          mul_zero, zero_mul, sub_zero, add_zero]
    have hpt : rayPoint (ρ z.arg) ‖z‖ = rayPoint (ρ 0) (a * ‖z_x t_xs‖ + b * ‖z_w t_ws‖) := by
      rw [hz_polar, arg_polar_Ioo hrad_pos (by linarith only [pi_pos]) pi_pos.le,
        norm_polar_pos hrad_pos.le]
    have hq0_eq : γ_x t_xs = rayPoint (ρ 0) ‖z_x t_xs‖ := by
      rw [(hγx_proj t_xs ht_xs_mem).2.2, ht_xs_arg]
      congr 1; dsimp only [ρ, joinedArc]; rw [ite_eq_left le_rfl, sub_zero]
    have hq1_eq : γ_w t_ws = rayPoint (ρ 0) ‖z_w t_ws‖ := by
      rw [(hγw_proj t_ws ht_ws_mem).2.2, ht_ws_arg]
      congr 1; dsimp only [ρ, joinedArc]; rw [ite_eq_left le_rfl, sub_zero, hs_agree s_star ⟨hs0, le_rfl⟩]
    have hq0_le : ψ (rayPoint (ρ 0) ‖z_x t_xs‖) ≤ (Q₀.2 : EReal) := hq0_eq ▸ hγx_le t_xs ht_xs_mem
    have hq1_le : ψ (rayPoint (ρ 0) ‖z_w t_ws‖) ≤ (Q₁.2 : EReal) := hq1_eq ▸ hγw_le t_ws ht_ws_mem
    have hq0_dom : rayPoint (ρ 0) ‖z_x t_xs‖ ∈ dom ψ := lt_of_le_of_lt hq0_le (EReal.coe_lt_top _)
    have hq1_dom : rayPoint (ρ 0) ‖z_w t_ws‖ ∈ dom ψ := lt_of_le_of_lt hq1_le (EReal.coe_lt_top _)
    obtain ⟨γ_r, hγr, hγr_cv⟩ := hψ_conv _ hq0_dom _ hq1_dom
    have huniq := cone_ray_geodesic_unique hr_xs hr_ws hγr b ⟨hb, by linarith only [ha, hab]⟩
    rw [show 1 - b = a by linarith only [hab]] at huniq
    have hcv := hγr_cv (hγr.2.1.symm ▸ hq0_dom) (hγr.2.2.symm ▸ hq1_dom) b ⟨hb, by linarith only [ha, hab]⟩
    rw [hγr.2.1, hγr.2.2, show 1 - b = a by linarith only [hab], huniq] at hcv
    simp only [zero_div, zero_mul, sub_zero] at hcv
    rw [hpt, hh_eq]
    refine hcv.trans ?_
    rw [EReal.coe_le_coe_iff]
    have h0r : (ψ (rayPoint (ρ 0) ‖z_x t_xs‖)).toReal ≤ Q₀.2 := by
      rwa [← EReal.coe_toReal hq0_dom.ne (hψ_bot _), EReal.coe_le_coe_iff] at hq0_le
    have h1r : (ψ (rayPoint (ρ 0) ‖z_w t_ws‖)).toReal ≤ Q₁.2 := by
      rwa [← EReal.coe_toReal hq1_dom.ne (hψ_bot _), EReal.coe_le_coe_iff] at hq1_le
    nlinarith only [ha, hb, h0r, h1r]
  have hseg3 : ∀ p ∈ segment ℝ Q₁ P₁,
      p.1 ∈ truncatedSector θ_x' θ_w' ε ∧ ψ (rayPoint (ρ p.1.arg) ‖p.1‖) ≤ (p.2 : EReal) := by
    rintro ⟨z, h⟩ ⟨a, b, ha, hb, hab, heq⟩
    have hz_eq : z = a • Q₁.1 + b • P₁.1 := congrArg Prod.fst heq.symm
    have hh_eq : h = a * Q₁.2 + b * P₁.2 := congrArg Prod.snd heq.symm
    have hzW : z ∈ truncatedSector θ_x' θ_w' ε :=
      hz_eq ▸ convex_truncatedSector θ_x' θ_w' ε hQ₁_W hP₁_W ha hb hab
    refine ⟨hzW, ?_⟩
    set τ := a * t_ws + b * c_w
    have hτ_mem : τ ∈ Icc (0 : ℝ) 1 := ⟨by nlinarith only [ha, hb, ht_ws_mem.1, hcw.1],
      by nlinarith only [ha, hb, hab, ht_ws_mem.2, hcw.2]⟩
    have hzw_comb : z_w τ = a • z_w t_ws + b • z_w c_w := by
      have h1m : 1 - τ = a * (1 - t_ws) + b * (1 - c_w) := by
        calc 1 - τ = (a + b) - (a * t_ws + b * c_w) := by rw [hab]
          _ = a * (1 - t_ws) + b * (1 - c_w) := by ring
      apply Complex.ext <;>
        (simp only [z_w, Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero, zero_mul, add_zero];
         rw [h1m]; ring)
    have hrot_eq : z = z_w τ * Complex.exp (((-s_star : ℝ) : ℂ) * Complex.I) := by
      have hr1 : Q₁.1 = z_w t_ws * Complex.exp (((-s_star : ℝ) : ℂ) * Complex.I) := by
        conv_rhs => rw [eq_polar_arg_norm (z_w t_ws)]
        rw [ht_ws_arg]
        apply Complex.ext
        · simp only [Q₁, polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            cos_zero, mul_one, cos_neg, sin_neg]
          have hsc := sin_sq_add_cos_sq s_star
          calc ‖z_w t_ws‖ = ‖z_w t_ws‖ * (sin s_star ^ 2 + cos s_star ^ 2) := by rw [hsc, mul_one]
            _ = ‖z_w t_ws‖ * cos s_star * cos s_star - ‖z_w t_ws‖ * sin s_star * -sin s_star := by ring
        · simp only [Q₁, polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            sin_zero, mul_zero, cos_neg, sin_neg]; ring
      have hr2 : P₁.1 = z_w c_w * Complex.exp (((-s_star : ℝ) : ℂ) * Complex.I) := by
        conv_rhs => rw [eq_polar_arg_norm (z_w c_w)]
        apply Complex.ext
        · simp only [P₁, polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            show θ_w' = (z_w c_w).arg - s_star from rfl, cos_sub, cos_neg, sin_neg]; ring
        · simp only [P₁, polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            show θ_w' = (z_w c_w).arg - s_star from rfl, sin_sub, cos_neg, sin_neg]; ring
      rw [hz_eq, hzw_comb, hr1, hr2]; simp only [Complex.real_smul]; ring
    have hnorm_eq : ‖z‖ = ‖z_w τ‖ := by
      rw [hrot_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have harg_eq : z.arg = (z_w τ).arg - s_star := by
      have hp_polar : z = polar ((z_w τ).arg - s_star) ‖z_w τ‖ := by
        rw [hrot_eq]; conv_lhs => rw [eq_polar_arg_norm (z_w τ)]
        apply Complex.ext
        · simp only [polar, Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            cos_sub, cos_neg, sin_neg]; ring
        · simp only [polar, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
            sin_sub, cos_neg, sin_neg]; ring
      have hτ_arg := (hγw_proj τ hτ_mem).2.1
      rw [hp_polar, arg_polar_Ioo (hγw_proj τ hτ_mem).1
        (by linarith only [hτ_arg.1, hs_Lw, hLw_le, pi_pos])
        (by linarith only [hτ_arg.2, hLw_le, hs0, pi_pos])]
    have harg_nn : 0 ≤ z.arg := by
      have hz_props := mem_truncatedSector_props hθx'0 hθx'_half hθw'0 hθw'_half hlt_c hε hzW
      have him_nn : 0 ≤ z.im := by
        rw [hz_eq]
        simp only [Q₁, P₁, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, polar, sin_zero, mul_zero, zero_mul, add_zero, zero_add]
        have hsin_nn : 0 ≤ sin θ_w' :=
          sin_nonneg_of_nonneg_of_le_pi hθw'0 (hθw'_half.trans (by linarith only [pi_pos]))
        exact mul_nonneg hb (mul_nonneg hr_cw.le hsin_nn)
      by_contra hneg_a
      push Not at hneg_a
      have hsin_n : sin z.arg < 0 := by
        have := sin_pos_of_pos_of_lt_pi (show 0 < -z.arg by linarith only [hneg_a])
          (by linarith only [hz_props.2.2.1, hθx'_half, pi_pos])
        rwa [sin_neg, neg_pos] at this
      have him_n : z.im < 0 := by
        rw [← polar_im_eq z]
        exact mul_neg_of_pos_of_neg (hε.trans_le hz_props.1) hsin_n
      linarith only [him_nn, him_n]
    have hpt_eq : rayPoint (ρ z.arg) ‖z‖ = γ_w τ := by
      rw [(hγw_proj τ hτ_mem).2.2, hnorm_eq]
      congr 1
      dsimp only [ρ, joinedArc]
      rcases harg_nn.eq_or_lt with h0 | hpos_a
      · rw [ite_eq_left h0.symm.le, ← h0, sub_zero, hs_agree s_star ⟨hs0, le_rfl⟩,
          show s_star = (z_w τ).arg by linarith only [harg_eq, h0]]
      · rw [ite_eq_right hpos_a.not_ge, harg_eq, add_sub_cancel]
    have hh_comb : h = (1 - τ) * ha_val + τ * hw_val := by
      rw [hh_eq]; simp only [Q₁, P₁, τ]
      calc a * ((1 - t_ws) * ha_val + t_ws * hw_val) + b * ((1 - c_w) * ha_val + c_w * hw_val)
          = ((a + b) - (a * t_ws + b * c_w)) * ha_val + (a * t_ws + b * c_w) * hw_val := by ring
        _ = (1 - (a * t_ws + b * c_w)) * ha_val + (a * t_ws + b * c_w) * hw_val := by rw [hab]
    rw [hpt_eq, hh_comb]
    exact hγw_le τ hτ_mem
  exact acute_strict_sector_epigraph_convex G hθx'0 hθx'_half hθw'0 hθw'_half hlt_c hε
    hloc' hψ_bot hψ_lsc hψ_conv hseg1 hseg2 hseg3

/-- **Proposition (*The acute diameter bound*, `graph-links.tex:173–184`):**
On any finite connected metric graph `G : FiniteMetricLink Γ` with `∀ u v : Γ, dist u v ≤ π / 2`,
every proper lower semicontinuous weakly geodesically `λ`-convex energy `φ : PhysicalCone Γ → EReal`
satisfies the AGS joint comparison `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w`
for all `a, x, w ∈ dom φ`. -/
theorem FiniteMetricLink.acuteDiameter_jointComparison (G : FiniteMetricLink Γ)
    (hdiam : ∀ u v : Γ, dist u v ≤ π / 2)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    {a x w : PhysicalCone Γ} (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  have hψ_bot : NeverBot (shiftEnergy φ lam) := shiftEnergy_neverBot hbot lam
  have hψ_lsc : LowerSemicontinuous (shiftEnergy φ lam) := shiftEnergy_lsc hbot hlsc lam
  have hψ_conv : MSConvex (shiftEnergy φ lam) 0 := shiftEnergy_msConvex hbot hconv
  set ψ := shiftEnergy φ lam
  have haψ : a ∈ dom ψ := shiftEnergy_mem_dom.mpr ha
  have hxψ : x ∈ dom ψ := shiftEnergy_mem_dom.mpr hx
  have hwψ : w ∈ dom ψ := shiftEnergy_mem_dom.mpr hw
  -- Case 1: `a = apex`
  rcases eq_apex_or_rayPoint' a with rfl | ⟨α_a, r_a, hra, rfl⟩
  · obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv x hxψ w hwψ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ by
        rw [dist_apex_left, dist_apex_left, dist_apex_left]
        have hrad_eq := radius_sq_on_segment hγ.1 ht
        rw [hγ.2.1, hγ.2.2] at hrad_eq
        exact hrad_eq.le)
      (fun t ht ↦ ?_)
    have hcv := hγ_cv (hγ.2.1.symm ▸ hxψ) (hγ.2.2.symm ▸ hwψ) t ht
    rw [hγ.2.1, hγ.2.2] at hcv
    simpa only [zero_div, zero_mul, sub_zero] using hcv
  -- Case 2: `x = apex`
  rcases eq_apex_or_rayPoint' x with rfl | ⟨α_x, r_x, hrx, rfl⟩
  · obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv apex hxψ w hwψ
    have huniq := cone_apex_geodesic_unique w hγ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [huniq t ht, dist_apex_right, dist_apex_left, radius_rayPoint' α_a hra.le]
      rcases eq_apex_or_rayPoint' w with rfl | ⟨α_w, r_w, hrw, rfl⟩
      · simp [scale_apex, radius_apex, dist_apex_right, radius_rayPoint' α_a hra.le]; linarith
      · have hscale : scale t (rayPoint α_w r_w) = rayPoint α_w (t * r_w) := by
          rcases ht.1.eq_or_lt with rfl | ht_pos
          · simp [rayPoint]
          · simp only [rayPoint, unitLift, scale_positive hrw, scale_positive ht_pos,
              scale_positive (mul_pos ht_pos hrw)]
            congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
        rw [hscale, radius_rayPoint' α_w hrw.le,
          dist_sq_rayPoint α_a α_w hra.le (mul_nonneg ht.1 hrw.le),
          dist_sq_rayPoint α_a α_w hra.le hrw.le]
        linarith
    · have hcv := hγ_cv (hγ.2.1.symm ▸ hxψ) (hγ.2.2.symm ▸ hwψ) t ht
      rw [hγ.2.1, hγ.2.2] at hcv
      simpa only [zero_div, zero_mul, sub_zero] using hcv
  -- Case 3: `w = apex`
  rcases eq_apex_or_rayPoint' w with rfl | ⟨α_w, r_w, hrw, rfl⟩
  · obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv (rayPoint α_x r_x) hxψ apex hwψ
    have huniq := cone_to_apex_geodesic_unique (rayPoint α_x r_x) hγ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [huniq t ht, dist_apex_right, dist_apex_right, radius_rayPoint' α_a hra.le,
        radius_rayPoint' α_x hrx.le]
      have hscale : scale (1 - t) (rayPoint α_x r_x) = rayPoint α_x ((1 - t) * r_x) := by
        rcases (sub_nonneg.mpr ht.2).eq_or_lt with h0 | ht_pos
        · rw [← h0]; simp [rayPoint]
        · simp only [rayPoint, unitLift, scale_positive hrx, scale_positive ht_pos,
            scale_positive (mul_pos ht_pos hrx)]
          congr 1; exact Prod.ext rfl (Subtype.ext (by simp))
      rw [hscale, dist_sq_rayPoint α_a α_x hra.le (mul_nonneg (sub_nonneg.mpr ht.2) hrx.le),
        dist_sq_rayPoint α_a α_x hra.le hrx.le]
      linarith
    · have hcv := hγ_cv (hγ.2.1.symm ▸ hxψ) (hγ.2.2.symm ▸ hwψ) t ht
      rw [hγ.2.1, hγ.2.2] at hcv
      simpa only [zero_div, zero_mul, sub_zero] using hcv
  -- Case 4: `α_x = α_w` (same ray!)
  by_cases hxw : α_x = α_w
  · subst hxw
    obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv (rayPoint α_x r_x) hxψ (rayPoint α_x r_w) hwψ
    have huniq := cone_ray_geodesic_unique hrx hrw hγ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_)
      (fun t ht ↦ ?_)
    · rw [huniq t ht, dist_sq_rayPoint α_a α_x hra.le (by nlinarith only [ht.1, ht.2, hrx, hrw]),
        dist_sq_rayPoint α_a α_x hra.le hrx.le, dist_sq_rayPoint α_a α_x hra.le hrw.le,
        dist_sq_rayPoint α_x α_x hrx.le hrw.le, dist_self, min_eq_right pi_pos.le, cos_zero]
      linarith
    · have hcv := hγ_cv (hγ.2.1.symm ▸ hxψ) (hγ.2.2.symm ▸ hwψ) t ht
      rw [hγ.2.1, hγ.2.2] at hcv
      simpa only [zero_div, zero_mul, sub_zero] using hcv
  -- Case 5: Three positive radii and `α_x ≠ α_w`!
  -- Take `MSConvex ψ 0`-admissible spokes `γ_x` (`a → x`) and `γ_w` (`a → w`)!
  obtain ⟨γ_x, hγx, hγx_cv⟩ := hψ_conv (rayPoint α_a r_a) haψ (rayPoint α_x r_x) hxψ
  obtain ⟨γ_w, hγw, hγw_cv⟩ := hψ_conv (rayPoint α_a r_a) haψ (rayPoint α_w r_w) hwψ
  set ha_val := (ψ (rayPoint α_a r_a)).toReal
  set hx_val := (ψ (rayPoint α_x r_x)).toReal
  set hw_val := (ψ (rayPoint α_w r_w)).toReal
  have hγx_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ_x t) ≤ (((1 - t) * ha_val + t * hx_val : ℝ) : EReal) := by
    intro t ht
    have hcv := hγx_cv (hγx.2.1.symm ▸ haψ) (hγx.2.2.symm ▸ hxψ) t ht
    rw [hγx.2.1, hγx.2.2] at hcv
    simpa only [zero_div, zero_mul, sub_zero] using hcv
  have hγw_le : ∀ t ∈ Icc (0 : ℝ) 1, ψ (γ_w t) ≤ (((1 - t) * ha_val + t * hw_val : ℝ) : EReal) := by
    intro t ht
    have hcv := hγw_cv (hγw.2.1.symm ▸ haψ) (hγw.2.2.symm ▸ hwψ) t ht
    rw [hγw.2.1, hγw.2.2] at hcv
    simpa only [zero_div, zero_mul, sub_zero] using hcv
  -- Helper: unify the `L = 0` and `L > 0` spoke angular projections!
  -- For any `β, r_β > 0`, `dist α_a β ≤ π / 2`, and `γ` from `a` to `rayPoint β r_β`,
  -- build a unit-speed link geodesic `η : [0, L] → Γ` with `η 0 = α_a, η L = β` and
  -- `∀ t ∈ [0, 1], γ t = rayPoint (η (z t).arg) ‖z t‖`!
  have spoke_proj : ∀ {β : Γ} {r_β : ℝ} (hrβ : 0 < r_β) {γ : ℝ → PhysicalCone Γ}
      (_hγ : IsGeodesicBetween γ (rayPoint α_a r_a) (rayPoint β r_β)),
      let L := dist α_a β
      let z : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_a + t • polar L r_β
      ∃ η : ℝ → Γ, η 0 = α_a ∧ η L = β ∧
        (∀ u₁ ∈ Icc 0 L, ∀ u₂ ∈ Icc 0 L, dist (η u₁) (η u₂) = |u₁ - u₂|) ∧
        (∀ t ∈ Icc (0 : ℝ) 1, 0 < ‖z t‖ ∧ (z t).arg ∈ Icc 0 L ∧ γ t = rayPoint (η (z t).arg) ‖z t‖) := by
    intro β r_β hrβ γ hγ
    dsimp only
    by_cases h0 : α_a = β
    · subst h0
      refine ⟨fun _ ↦ α_a, rfl, rfl, fun u₁ hu₁ u₂ hu₂ ↦ ?_, fun t ht ↦ ?_⟩
      · rw [dist_self] at hu₁ hu₂ ⊢
        have : u₁ = 0 := le_antisymm hu₁.2 hu₁.1
        have : u₂ = 0 := le_antisymm hu₂.2 hu₂.1
        simp [*]
      · rw [dist_self]
        have hrad_pos : 0 < (1 - t) * r_a + t * r_β := by
          rcases ht.1.eq_or_lt with rfl | ht0
          · linarith only [hra]
          · nlinarith only [ht0, sub_nonneg.mpr ht.2, hra, hrβ]
        have hz_eq : (1 - t) • polar 0 r_a + t • polar 0 r_β = polar 0 ((1 - t) * r_a + t * r_β) := by
          apply Complex.ext <;> simp [polar]
        rw [hz_eq, norm_polar_pos hrad_pos.le, arg_polar_Ioo hrad_pos (by linarith only [pi_pos]) pi_pos.le]
        exact ⟨hrad_pos, ⟨le_rfl, le_rfl⟩, cone_ray_geodesic_unique hra hrβ hγ t ht⟩
    · exact cone_geodesic_angular_projection hra hrβ (dist_pos.mpr h0)
        ((hdiam α_a β).trans_lt (by linarith only [pi_pos])) hγ
  obtain ⟨η_x, hηx0, hηxL, hηx_iso, hγx_proj⟩ := spoke_proj hrx hγx
  obtain ⟨η_w, hηw0, hηwL, hηw_iso, hγw_proj⟩ := spoke_proj hrw hγw
  set L_x := dist α_a α_x
  set L_w := dist α_a α_w
  have hLx_le : L_x ≤ π / 2 := hdiam α_a α_x
  have hLw_le : L_w ≤ π / 2 := hdiam α_a α_w
  -- Glue `η_x` and `η_w` along their longest common prefix `s_star`!
  obtain ⟨s_star, hs_mem, hs_agree, hρ_loc, hρ_anchor, hρ_lip⟩ :=
    G.localIsometry_longest_prefix dist_nonneg dist_nonneg hηx_iso hηw_iso (hηx0.trans hηw0.symm)
  set ρ := joinedArc η_x η_w s_star
  set θ_x := L_x - s_star
  set θ_w := L_w - s_star
  have hs0 : 0 ≤ s_star := hs_mem.1
  have hs_Lx : s_star ≤ L_x := hs_mem.2.trans (min_le_left _ _)
  have hs_Lw : s_star ≤ L_w := hs_mem.2.trans (min_le_right _ _)
  have hθx0 : 0 ≤ θ_x := sub_nonneg.mpr hs_Lx
  have hθw0 : 0 ≤ θ_w := sub_nonneg.mpr hs_Lw
  have hθx_le : θ_x ≤ π / 2 := by linarith only [hLx_le, hs0]
  have hθw_le : θ_w ≤ π / 2 := by linarith only [hLw_le, hs0]
  have hsum_pos : 0 < θ_x + θ_w := by
    by_contra hnp
    push Not at hnp
    have hx0 : θ_x = 0 := by linarith only [hθx0, hθw0, hnp]
    have hw0 : θ_w = 0 := by linarith only [hθx0, hθw0, hnp]
    have hLx_eq : L_x = s_star := by linarith only [hx0]
    have hLw_eq : L_w = s_star := by linarith only [hw0]
    have : α_x = α_w := by
      rw [← hηxL, ← hηwL, hLx_eq, hLw_eq]; exact hs_agree s_star ⟨hs0, le_rfl⟩
    exact hxw this
  have hsum_le : θ_x + θ_w ≤ π := by linarith only [hθx_le, hθw_le]
  have hρ_start : ρ (-θ_x) = α_x := by
    simp only [ρ, joinedArc, ite_eq_left (by linarith only [hθx0] : -θ_x ≤ 0),
      show s_star - -θ_x = L_x by ring, hηxL]
  have hρ_end : ρ θ_w = α_w := by
    rcases hθw0.eq_or_lt with h0 | hpos
    · rw [← h0]; simp only [ρ, joinedArc, ite_eq_left le_rfl, sub_zero]
      rw [hs_agree s_star ⟨hs0, le_rfl⟩, show s_star = L_w by linarith only [h0], hηwL]
    · simp only [ρ, joinedArc, ite_eq_right hpos.not_ge, show s_star + θ_w = L_w by ring, hηwL]
  -- Helper: given any cut fractions `c_x, c_w ∈ (0, 1]` on `γ_x, γ_w` whose projection angles
  -- `u_x = (z_x c_x).arg ≥ s_star`, `u_w = (z_w c_w).arg ≥ s_star` satisfy
  -- `0 < (u_x - s_star) + (u_w - s_star) < π`, produce the shifted-energy bound along the
  -- planar model chord between `γ_x c_x` and `γ_w c_w`!
  let z_x : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_a + t • polar L_x r_x
  let z_w : ℝ → ℂ := fun t ↦ (1 - t) • polar 0 r_a + t • polar L_w r_w
  -- Master helper for ANY cut points `c_x, c_w ∈ [0, 1]` above `s_star` with strict total angle `< π`!
  have hstrict_chord : ∀ {c_x c_w : ℝ} (hcx : c_x ∈ Icc (0 : ℝ) 1) (hcw : c_w ∈ Icc (0 : ℝ) 1),
      let u_x := (z_x c_x).arg
      let u_w := (z_w c_w).arg
      s_star ≤ u_x → s_star ≤ u_w → 0 < (u_x - s_star) + (u_w - s_star) →
      (u_x - s_star) + (u_w - s_star) < π →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let z_c := (1 - t) • polar (-(u_x - s_star)) ‖z_x c_x‖ + t • polar (u_w - s_star) ‖z_w c_w‖
        ψ (rayPoint (ρ z_c.arg) ‖z_c‖) ≤
          (((1 - t) * ((1 - c_x) * ha_val + c_x * hx_val) +
            t * ((1 - c_w) * ha_val + c_w * hw_val) : ℝ) : EReal) :=
    fun hcx hcw hux huw hpos_c hlt_c ↦
      acute_strict_chord G hψ_bot hψ_lsc hψ_conv hra hrx hrw hLx_le hLw_le hs0 hs_Lx hs_Lw
        hs_agree hρ_loc hγx_proj hγw_proj hγx_le hγw_le hcx hcw hux huw hpos_c hlt_c
  -- Split into strict angle `θ_x + θ_w < π` vs boundary angle `θ_x + θ_w = π`!
  rcases hsum_le.eq_or_lt with hsum_eq | hsum_lt
  · -- **Subcase `θ_x + θ_w = π`:** forces `s_star = 0`, `L_x = π / 2`, `L_w = π / 2`!
    have hs_zero : s_star = 0 := by linarith only [hsum_eq, hLx_le, hLw_le, hs0]
    have hLx_eq : L_x = π / 2 := by linarith only [hsum_eq, hLx_le, hLw_le, hs_zero]
    have hLw_eq : L_w = π / 2 := by linarith only [hsum_eq, hLx_le, hLw_le, hs_zero]
    have hθx_eq : θ_x = π / 2 := by linarith only [hLx_eq, hs_zero]
    have hθw_eq : θ_w = π / 2 := by linarith only [hLw_eq, hs_zero]
    -- Target radial apex-crossing curve `γ_ap : x → apex → w` of model length `D = r_x + r_w`!
    let q : ℝ → ℝ := fun t ↦ (1 - t) * (-r_x) + t * r_w
    let γ_ap : ℝ → PhysicalCone Γ := fun t ↦
      if q t ≤ 0 then rayPoint α_x (-q t) else rayPoint α_w (q t)
    have hγ0 : γ_ap 0 = rayPoint α_x r_x := by
      have hq0 : q 0 = -r_x := by simp [q]
      simp only [γ_ap, hq0, ite_eq_left (by linarith only [hrx] : -r_x ≤ 0), neg_neg]
    have hγ1 : γ_ap 1 = rayPoint α_w r_w := by
      have hq1 : q 1 = r_w := by simp [q]
      simp only [γ_ap, hq1, ite_eq_right (by linarith only [hrw] : ¬r_w ≤ 0)]
    have hD : dist (rayPoint α_x r_x) (rayPoint α_w r_w) ≤ r_x + r_w := by
      calc dist (rayPoint α_x r_x) (rayPoint α_w r_w)
          ≤ dist (rayPoint α_x r_x) apex + dist apex (rayPoint α_w r_w) := dist_triangle _ _ _
        _ = r_x + r_w := by rw [dist_apex_right, dist_apex_left, radius_rayPoint' α_x hrx.le,
            radius_rayPoint' α_w hrw.le]
    have hrad_ap : ∀ t ∈ Icc (0 : ℝ) 1,
        radius (γ_ap t) ^ 2 =
          (1 - t) * radius (rayPoint α_x r_x) ^ 2 + t * radius (rayPoint α_w r_w) ^ 2 -
            t * (1 - t) * (r_x + r_w) ^ 2 := by
      intro t _
      rw [radius_rayPoint' α_x hrx.le, radius_rayPoint' α_w hrw.le]
      dsimp only [γ_ap]
      split_ifs with hq
      · rw [radius_rayPoint' α_x (by linarith only [hq])]; simp only [q]; ring
      · rw [radius_rayPoint' α_w (by linarith only [hq])]; simp only [q]; ring
    have hcat_ap : ∀ t ∈ Icc (0 : ℝ) 1,
        dist (rayPoint α_a r_a) (γ_ap t) ^ 2 ≤
          (1 - t) * dist (rayPoint α_a r_a) (rayPoint α_x r_x) ^ 2 +
            t * dist (rayPoint α_a r_a) (rayPoint α_w r_w) ^ 2 -
            t * (1 - t) * (r_x + r_w) ^ 2 := by
      intro t ht
      have hcat := cone_model_cat0_apex hra.le hrx.le hrw.le hs0 hsum_eq.symm.le ht
      dsimp only at hcat
      rw [dist_sq_rayPoint α_a α_x hra.le hrx.le, dist_sq_rayPoint α_a α_w hra.le hrw.le,
        show dist α_a α_x = s_star + θ_x by ring, show dist α_a α_w = s_star + θ_w by ring]
      dsimp only [γ_ap]
      split_ifs with hq
      · rw [dist_sq_rayPoint α_a α_x hra.le (by linarith only [hq]),
          show dist α_a α_x = s_star + θ_x by ring]
        rw [abs_of_nonpos hq, ite_eq_left hq] at hcat
        linarith only [hcat]
      · push Not at hq
        rw [dist_sq_rayPoint α_a α_w hra.le hq.le,
          show dist α_a α_w = s_star + θ_w by ring]
        rw [abs_of_pos hq, ite_eq_right hq.not_ge] at hcat
        linarith only [hcat]
    -- Energy bound `ψ (γ_ap t) ≤ (1 - t) hx_val + t hw_val` by cutting spokes inward `c_n = 1 - 1 / (n + 2)`!
    have hψ_ap : ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (γ_ap t) ≤ (((1 - t) * hx_val + t * hw_val : ℝ) : EReal) := by
      intro t ht
      let c : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
      have hc_mem : ∀ n : ℕ, c n ∈ Ioo (0 : ℝ) 1 := fun n ↦ by
        have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have hlt1 : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one hn).mpr (by linarith only [Nat.cast_nonneg (α := ℝ) n])
        exact ⟨by simp only [c]; linarith only [hlt1], by simp only [c]; linarith only [div_pos one_pos hn]⟩
      -- For every `n`, `(z_x (c n)).arg < π / 2` and `(z_w (c n)).arg < π / 2` strictly!
      have harg_x_lt : ∀ n : ℕ, (z_x (c n)).arg < π / 2 := by
        intro n
        have hre : 0 < (z_x (c n)).re := by
          simp only [z_x, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, polar, cos_zero, hLx_eq, cos_pi_div_two, mul_one, mul_zero,
            zero_mul, sub_zero, add_zero]
          exact mul_pos (sub_pos.mpr (hc_mem n).2) hra
        have hcos_p : 0 < cos (z_x (c n)).arg := by
          have := polar_re_eq (z_x (c n))
          exact pos_of_mul_pos_right (this.symm ▸ hre) (hγx_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).1.le
        have hmem := (hγx_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).2.1
        have hle : (z_x (c n)).arg ≤ π / 2 := hLx_eq ▸ hmem.2
        exact lt_of_le_of_ne hle (fun heq ↦ by rw [heq, cos_pi_div_two] at hcos_p; exact lt_irrefl 0 hcos_p)
      have harg_w_lt : ∀ n : ℕ, (z_w (c n)).arg < π / 2 := by
        intro n
        have hre : 0 < (z_w (c n)).re := by
          simp only [z_w, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, polar, cos_zero, hLw_eq, cos_pi_div_two, mul_one, mul_zero,
            zero_mul, sub_zero, add_zero]
          exact mul_pos (sub_pos.mpr (hc_mem n).2) hra
        have hcos_p : 0 < cos (z_w (c n)).arg := by
          have := polar_re_eq (z_w (c n))
          exact pos_of_mul_pos_right (this.symm ▸ hre) (hγw_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).1.le
        have hmem := (hγw_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).2.1
        have hle : (z_w (c n)).arg ≤ π / 2 := hLw_eq ▸ hmem.2
        exact lt_of_le_of_ne hle (fun heq ↦ by rw [heq, cos_pi_div_two] at hcos_p; exact lt_irrefl 0 hcos_p)
      have harg_x_pos : ∀ n : ℕ, 0 < (z_x (c n)).arg := by
        intro n
        have him : 0 < (z_x (c n)).im := by
          simp only [z_x, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, polar, sin_zero, hLx_eq, sin_pi_div_two, mul_one, mul_zero,
            zero_mul, add_zero, zero_add]
          exact mul_pos (hc_mem n).1 hrx
        have hsin_p : 0 < sin (z_x (c n)).arg :=
          pos_of_mul_pos_right ((polar_im_eq _).symm ▸ him) (hγx_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).1.le
        have hmem := (hγx_proj (c n) ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩).2.1
        exact lt_of_le_of_ne hmem.1 (fun heq ↦ by rw [← heq, sin_zero] at hsin_p; exact lt_irrefl 0 hsin_p)
      -- Sequence of approximating points `y_n = rayPoint (ρ (z_n).arg) ‖z_n‖`!
      let z_seq : ℕ → ℂ := fun n ↦
        (1 - t) • polar (-(z_x (c n)).arg) ‖z_x (c n)‖ + t • polar ((z_w (c n)).arg) ‖z_w (c n)‖
      let y_seq : ℕ → PhysicalCone Γ := fun n ↦ rayPoint (ρ (z_seq n).arg) ‖z_seq n‖
      have hy_le : ∀ n : ℕ, ψ (y_seq n) ≤
          (((1 - t) * ((1 - c n) * ha_val + c n * hx_val) +
            t * ((1 - c n) * ha_val + c n * hw_val) : ℝ) : EReal) := by
        intro n
        have hcm : c n ∈ Icc (0 : ℝ) 1 := ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩
        have hux_nn : 0 ≤ (z_x (c n)).arg := (hγx_proj (c n) hcm).2.1.1
        have huw_nn : 0 ≤ (z_w (c n)).arg := (hγw_proj (c n) hcm).2.1.1
        have hres := hstrict_chord hcm hcm (by linarith only [hs_zero, hux_nn])
          (by linarith only [hs_zero, huw_nn])
          (by linarith only [hs_zero, harg_x_pos n, huw_nn])
          (by linarith only [hs_zero, harg_x_lt n, harg_w_lt n]) t ht
        simpa only [y_seq, z_seq, hs_zero, sub_zero] using hres
      -- Prove convergence `y_seq n → γ_ap t` as `n → ∞`!
      have hc_tend : Tendsto c atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        simpa only [sub_zero] using tendsto_const_nhds.sub h0
      have hzx_tend : Tendsto (fun n ↦ z_x (c n)) atTop (𝓝 (polar (π / 2) r_x)) := by
        have hcont : Continuous z_x := by unfold z_x; fun_prop
        have h1 : z_x 1 = polar (π / 2) r_x := by simp [z_x, hLx_eq]
        exact h1 ▸ hcont.continuousAt.tendsto.comp hc_tend
      have hzw_tend : Tendsto (fun n ↦ z_w (c n)) atTop (𝓝 (polar (π / 2) r_w)) := by
        have hcont : Continuous z_w := by unfold z_w; fun_prop
        have h1 : z_w 1 = polar (π / 2) r_w := by simp [z_w, hLw_eq]
        exact h1 ▸ hcont.continuousAt.tendsto.comp hc_tend
      have hslit_x : polar (π / 2) r_x ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [polar, hrx.ne']))
      have hslit_w : polar (π / 2) r_w ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [polar, hrw.ne']))
      have harg_x_tend : Tendsto (fun n ↦ (z_x (c n)).arg) atTop (𝓝 (π / 2)) := by
        have h1 : (polar (π / 2) r_x).arg = π / 2 :=
          arg_polar_Ioo hrx (by linarith only [pi_pos]) (by linarith only [pi_pos])
        exact h1 ▸ (Complex.continuousAt_arg hslit_x).tendsto.comp hzx_tend
      have harg_w_tend : Tendsto (fun n ↦ (z_w (c n)).arg) atTop (𝓝 (π / 2)) := by
        have h1 : (polar (π / 2) r_w).arg = π / 2 :=
          arg_polar_Ioo hrw (by linarith only [pi_pos]) (by linarith only [pi_pos])
        exact h1 ▸ (Complex.continuousAt_arg hslit_w).tendsto.comp hzw_tend
      have hnorm_x_tend : Tendsto (fun n ↦ ‖z_x (c n)‖) atTop (𝓝 r_x) := by
        have h1 : ‖polar (π / 2) r_x‖ = r_x := norm_polar_pos hrx.le
        exact h1 ▸ continuous_norm.continuousAt.tendsto.comp hzx_tend
      have hnorm_w_tend : Tendsto (fun n ↦ ‖z_w (c n)‖) atTop (𝓝 r_w) := by
        have h1 : ‖polar (π / 2) r_w‖ = r_w := norm_polar_pos hrw.le
        exact h1 ▸ continuous_norm.continuousAt.tendsto.comp hzw_tend
      have hpol_cont : Continuous (fun p : ℝ × ℝ ↦ polar p.1 p.2) := by
        have : (fun p : ℝ × ℝ ↦ polar p.1 p.2) =
            fun p ↦ Complex.ofReal (p.2 * cos p.1) + Complex.ofReal (p.2 * sin p.1) * Complex.I := by
          funext p; apply Complex.ext <;>
            simp only [polar, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
              mul_one, sub_zero, add_zero, zero_add]
        rw [this]
        fun_prop
      have hzseq_tend : Tendsto z_seq atTop (𝓝 (⟨0, q t⟩ : ℂ)) := by
        have hlim_eq : (1 - t) • polar (-(π / 2)) r_x + t • polar (π / 2) r_w = ⟨0, q t⟩ := by
          apply Complex.ext
          · simp only [polar, Complex.add_re, Complex.real_smul, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, cos_neg, cos_pi_div_two, mul_zero,
              zero_mul, sub_zero, add_zero]
          · simp only [q, polar, Complex.add_im, Complex.real_smul, Complex.mul_im,
              Complex.ofReal_re, Complex.ofReal_im, sin_neg, sin_pi_div_two, mul_one,
              zero_mul, add_zero]; ring
        rw [← hlim_eq]
        have hx_p : Tendsto (fun n ↦ polar (-(z_x (c n)).arg) ‖z_x (c n)‖) atTop (𝓝 (polar (-(π / 2)) r_x)) :=
          hpol_cont.continuousAt.tendsto.comp (harg_x_tend.neg.prodMk_nhds hnorm_x_tend)
        have hw_p : Tendsto (fun n ↦ polar ((z_w (c n)).arg) ‖z_w (c n)‖) atTop (𝓝 (polar (π / 2) r_w)) :=
          hpol_cont.continuousAt.tendsto.comp (harg_w_tend.prodMk_nhds hnorm_w_tend)
        exact (tendsto_const_nhds.smul hx_p).add (tendsto_const_nhds.smul hw_p)
      have hy_tend : Tendsto y_seq atTop (𝓝 (γ_ap t)) := by
        have hρ_cont : ContinuousOn ρ (Icc (-θ_x) θ_w) :=
          (LipschitzOnWith.of_dist_le_mul (K := 1) (fun u₁ hu₁ u₂ hu₂ ↦ by
            simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using hρ_lip u₁ hu₁ u₂ hu₂)).continuousOn
        have harg_in : ∀ n : ℕ, (z_seq n).arg ∈ Icc (-θ_x) θ_w := by
          intro n
          have hcm : c n ∈ Icc (0 : ℝ) 1 := ⟨(hc_mem n).1.le, (hc_mem n).2.le⟩
          have hux_nn : 0 ≤ (z_x (c n)).arg := (hγx_proj (c n) hcm).2.1.1
          have huw_nn : 0 ≤ (z_w (c n)).arg := (hγw_proj (c n) hcm).2.1.1
          have hux_le' : (z_x (c n)).arg < π / 2 := harg_x_lt n
          have huw_le' : (z_w (c n)).arg < π / 2 := harg_w_lt n
          have hre_pos : 0 < (z_seq n).re := by
            simp only [z_seq, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, polar, cos_neg, zero_mul, sub_zero]
            have hc1 : 0 < cos (z_x (c n)).arg := cos_pos_of_mem_Ioo ⟨by linarith only [hux_nn, pi_pos], hux_le'⟩
            have hc2 : 0 < cos (z_w (c n)).arg := cos_pos_of_mem_Ioo ⟨by linarith only [huw_nn, pi_pos], huw_le'⟩
            have hr1 : 0 < ‖z_x (c n)‖ := (hγx_proj (c n) hcm).1
            have hr2 : 0 < ‖z_w (c n)‖ := (hγw_proj (c n) hcm).1
            rcases eq_or_lt_of_le ht.1 with rfl | ht0
            · have hp1 := mul_pos hr1 hc1; linarith only [hp1]
            · have h1 := mul_nonneg (sub_nonneg.mpr ht.2) (mul_pos hr1 hc1).le
              have h2 := mul_pos ht0 (mul_pos hr2 hc2)
              linarith only [h1, h2]
          have harg_Ioo : (z_seq n).arg ∈ Ioo (-(π / 2)) (π / 2) := by
            have hcos_p : 0 < cos (z_seq n).arg := by
              have hne : 0 < ‖z_seq n‖ := norm_pos_iff.mpr (fun h0 ↦ by rw [h0] at hre_pos; simp at hre_pos)
              exact pos_of_mul_pos_right ((polar_re_eq _).symm ▸ hre_pos) hne.le
            have hlt_half : |(z_seq n).arg| < π / 2 := by
              by_contra hge; push Not at hge
              have hle_pi : |(z_seq n).arg| ≤ π := abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
              have := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith only [hle_pi, pi_pos])
              rw [cos_abs] at this; linarith only [hcos_p, this]
            exact abs_lt.mp hlt_half
          rw [hθx_eq, hθw_eq]; exact ⟨harg_Ioo.1.le, harg_Ioo.2.le⟩
        rcases lt_trichotomy (q t) 0 with hq_neg | hq_zero | hq_pos
        · -- `q t < 0`: `z_seq n → ⟨0, q t⟩` with `arg = -π/2` and `‖·‖ = -q t`, so `y_seq n → rayPoint α_x (-q t)`!
          have hγ_eq : γ_ap t = rayPoint α_x (-q t) := by simp only [γ_ap, ite_eq_left hq_neg.le]
          rw [hγ_eq]
          have hslit : (⟨0, q t⟩ : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hq_neg.ne)
          have harg_lim : (⟨0, q t⟩ : ℂ).arg = -(π / 2) := by
            have heq : (⟨0, q t⟩ : ℂ) = polar (-(π / 2)) (-q t) := by
              apply Complex.ext <;> simp [polar, cos_neg, sin_neg]
            rw [heq]; exact arg_polar_Ioo (neg_pos.mpr hq_neg) (by linarith only [pi_pos]) (by linarith only [pi_pos])
          have hnorm_lim : ‖(⟨0, q t⟩ : ℂ)‖ = -q t := by
            rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith only [hq_neg]), Complex.sq_norm, Complex.normSq_apply]; ring
          have harg_t : Tendsto (fun n ↦ (z_seq n).arg) atTop (𝓝 (-θ_x)) := by
            rw [hθx_eq, ← harg_lim]
            exact (Complex.continuousAt_arg hslit).tendsto.comp hzseq_tend
          have hnorm_t : Tendsto (fun n ↦ ‖z_seq n‖) atTop (𝓝 (-q t)) :=
            hnorm_lim ▸ continuous_norm.continuousAt.tendsto.comp hzseq_tend
          have hρ_t : Tendsto (fun n ↦ ρ (z_seq n).arg) atTop (𝓝 α_x) := by
            rw [← hρ_start]
            exact (hρ_cont (-θ_x) ⟨le_rfl, by linarith only [hθx0, hθw0]⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_t (Eventually.of_forall harg_in))
          -- `dist (rayPoint (ρ (z_seq n).arg) ‖z_seq n‖) (rayPoint α_x (-q t)) → 0`!
          rw [Metric.tendsto_atTop]
          intro η hη
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hnorm_t) (η / 2) (half_pos hη)
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hρ_t) (η / (2 * (-q t + 1)))
            (div_pos hη (by linarith only [hq_neg]))
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
          have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
          rw [Real.dist_eq] at h1
          have htri1 : dist (rayPoint (ρ (z_seq n).arg) ‖z_seq n‖) (rayPoint (ρ (z_seq n).arg) (-q t)) =
              |‖z_seq n‖ - (-q t)| := by
            rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) (by linarith only [hq_neg]),
              dist_self, min_eq_right pi_pos.le, cos_zero, sq_abs]; ring
          have htri2 : dist (rayPoint (ρ (z_seq n).arg) (-q t)) (rayPoint α_x (-q t)) ≤
              (-q t) * dist (ρ (z_seq n).arg) α_x := by
            have hq_nn : 0 ≤ -q t := by linarith only [hq_neg]
            have hsq := dist_sq_rayPoint (ρ (z_seq n).arg) α_x hq_nn hq_nn
            have h1m : 1 - cos (min π (dist (ρ (z_seq n).arg) α_x)) ≤ (min π (dist (ρ (z_seq n).arg) α_x)) ^ 2 / 2 := by
              have := Real.one_sub_sq_div_two_le_cos (x := min π (dist (ρ (z_seq n).arg) α_x)); linarith only [this]
            have hmsq : (min π (dist (ρ (z_seq n).arg) α_x)) ^ 2 ≤ dist (ρ (z_seq n).arg) α_x ^ 2 :=
              (sq_le_sq₀ (le_min pi_pos.le dist_nonneg) dist_nonneg).mpr (min_le_right _ _)
            exact (sq_le_sq₀ dist_nonneg (mul_nonneg hq_nn dist_nonneg)).mp
              (by rw [hsq]; nlinarith only [h1m, hmsq, sq_nonneg (-q t)])
          have h2_lt : (-q t) * dist (ρ (z_seq n).arg) α_x < η / 2 := by
            have hden : 0 < 2 * (-q t + 1) := by linarith only [hq_neg]
            have := (lt_div_iff₀ hden).mp h2
            nlinarith only [this, dist_nonneg (x := ρ (z_seq n).arg) (y := α_x)]
          calc dist (y_seq n) (rayPoint α_x (-q t))
              ≤ dist (rayPoint (ρ (z_seq n).arg) ‖z_seq n‖) (rayPoint (ρ (z_seq n).arg) (-q t)) +
                dist (rayPoint (ρ (z_seq n).arg) (-q t)) (rayPoint α_x (-q t)) := dist_triangle _ _ _
            _ < η := by linarith only [htri1, h1, htri2, h2_lt]
        · -- `q t = 0`: `‖z_seq n‖ → 0`, so `dist (y_seq n) apex = ‖z_seq n‖ → 0`!
          have hγ_eq : γ_ap t = apex := by simp only [γ_ap, hq_zero, le_refl, ↓reduceIte, neg_zero, rayPoint, scale_zero]
          rw [hγ_eq, Metric.tendsto_atTop]
          have hnorm0 : Tendsto (fun n ↦ ‖z_seq n‖) atTop (𝓝 0) := by
            have : (⟨0, q t⟩ : ℂ) = 0 := by rw [hq_zero]; rfl
            rw [this] at hzseq_tend
            simpa only [norm_zero, Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hzseq_tend
          intro η hη
          obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hnorm0) η hη
          refine ⟨N, fun n hn ↦ ?_⟩
          have hd : dist (y_seq n) apex = ‖z_seq n‖ := by
            rw [dist_apex_right, radius_rayPoint' _ (norm_nonneg _)]
          rw [hd]; simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] using hN n hn
        · -- `q t > 0`: symmetric, `y_seq n → rayPoint α_w (q t)`!
          have hγ_eq : γ_ap t = rayPoint α_w (q t) := by simp only [γ_ap, ite_eq_right hq_pos.not_ge]
          rw [hγ_eq]
          have hslit : (⟨0, q t⟩ : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hq_pos.ne')
          have harg_lim : (⟨0, q t⟩ : ℂ).arg = π / 2 := by
            have heq : (⟨0, q t⟩ : ℂ) = polar (π / 2) (q t) := by apply Complex.ext <;> simp [polar]
            rw [heq]; exact arg_polar_Ioo hq_pos (by linarith only [pi_pos]) (by linarith only [pi_pos])
          have hnorm_lim : ‖(⟨0, q t⟩ : ℂ)‖ = q t := by
            rw [← sq_eq_sq₀ (norm_nonneg _) hq_pos.le, Complex.sq_norm, Complex.normSq_apply]; ring
          have harg_t : Tendsto (fun n ↦ (z_seq n).arg) atTop (𝓝 θ_w) := by
            rw [hθw_eq, ← harg_lim]
            exact (Complex.continuousAt_arg hslit).tendsto.comp hzseq_tend
          have hnorm_t : Tendsto (fun n ↦ ‖z_seq n‖) atTop (𝓝 (q t)) :=
            hnorm_lim ▸ continuous_norm.continuousAt.tendsto.comp hzseq_tend
          have hρ_t : Tendsto (fun n ↦ ρ (z_seq n).arg) atTop (𝓝 α_w) := by
            rw [← hρ_end]
            exact (hρ_cont θ_w ⟨by linarith only [hθx0, hθw0], le_rfl⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg_t (Eventually.of_forall harg_in))
          rw [Metric.tendsto_atTop]
          intro η hη
          obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hnorm_t) (η / 2) (half_pos hη)
          obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hρ_t) (η / (2 * (q t + 1)))
            (div_pos hη (by linarith only [hq_pos]))
          refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
          have h1 := hN₁ n (le_trans (le_max_left _ _) hn)
          have h2 := hN₂ n (le_trans (le_max_right _ _) hn)
          rw [Real.dist_eq] at h1
          have htri1 : dist (rayPoint (ρ (z_seq n).arg) ‖z_seq n‖) (rayPoint (ρ (z_seq n).arg) (q t)) =
              |‖z_seq n‖ - q t| := by
            rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), dist_sq_rayPoint _ _ (norm_nonneg _) hq_pos.le,
              dist_self, min_eq_right pi_pos.le, cos_zero, sq_abs]; ring
          have htri2 : dist (rayPoint (ρ (z_seq n).arg) (q t)) (rayPoint α_w (q t)) ≤
              q t * dist (ρ (z_seq n).arg) α_w := by
            have hsq := dist_sq_rayPoint (ρ (z_seq n).arg) α_w hq_pos.le hq_pos.le
            have h1m : 1 - cos (min π (dist (ρ (z_seq n).arg) α_w)) ≤ (min π (dist (ρ (z_seq n).arg) α_w)) ^ 2 / 2 := by
              have := Real.one_sub_sq_div_two_le_cos (x := min π (dist (ρ (z_seq n).arg) α_w)); linarith only [this]
            have hmsq : (min π (dist (ρ (z_seq n).arg) α_w)) ^ 2 ≤ dist (ρ (z_seq n).arg) α_w ^ 2 :=
              (sq_le_sq₀ (le_min pi_pos.le dist_nonneg) dist_nonneg).mpr (min_le_right _ _)
            exact (sq_le_sq₀ dist_nonneg (mul_nonneg hq_pos.le dist_nonneg)).mp
              (by rw [hsq]; nlinarith only [h1m, hmsq, sq_nonneg (q t)])
          have h2_lt : q t * dist (ρ (z_seq n).arg) α_w < η / 2 := by
            have hden : 0 < 2 * (q t + 1) := by linarith only [hq_pos]
            have := (lt_div_iff₀ hden).mp h2
            nlinarith only [this, dist_nonneg (x := ρ (z_seq n).arg) (y := α_w)]
          calc dist (y_seq n) (rayPoint α_w (q t))
              ≤ dist (rayPoint (ρ (z_seq n).arg) ‖z_seq n‖) (rayPoint (ρ (z_seq n).arg) (q t)) +
                dist (rayPoint (ρ (z_seq n).arg) (q t)) (rayPoint α_w (q t)) := dist_triangle _ _ _
            _ < η := by linarith only [htri1, h1, htri2, h2_lt]
      -- Pass `n → ∞` by lower semicontinuity of `ψ`!
      by_contra hgt
      push Not at hgt
      obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real hgt
      have hb_gt : (1 - t) * hx_val + t * hw_val < b := EReal.coe_lt_coe_iff.mp hb1
      have hev1 := hy_tend.eventually (hψ_lsc (γ_ap t) (b : EReal) hb2)
      have hrhs_tend : Tendsto (fun n ↦ (1 - t) * ((1 - c n) * ha_val + c n * hx_val) +
          t * ((1 - c n) * ha_val + c n * hw_val)) atTop (𝓝 ((1 - t) * hx_val + t * hw_val)) := by
        have hcont : Continuous (fun r : ℝ ↦ (1 - t) * ((1 - r) * ha_val + r * hx_val) +
            t * ((1 - r) * ha_val + r * hw_val)) := by fun_prop
        have h1 : (1 - t) * ((1 - 1) * ha_val + 1 * hx_val) + t * ((1 - 1) * ha_val + 1 * hw_val) =
            (1 - t) * hx_val + t * hw_val := by ring
        exact h1 ▸ hcont.continuousAt.tendsto.comp hc_tend
      have hev2 := hrhs_tend.eventually (Iio_mem_nhds hb_gt)
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
      obtain ⟨hψN, hrN⟩ := hN N le_rfl
      have hlt_b : ψ (y_seq N) < (b : EReal) :=
        (hy_le N).trans_lt (EReal.coe_lt_coe_iff.mpr hrN)
      exact not_lt_of_ge hlt_b.le hψN
    exact jointComparison_of_model_bounds hbot hx hw hD hγ0 hγ1 hrad_ap hcat_ap hψ_ap
  · -- **Subcase `θ_x + θ_w < π`:** directly apply `hstrict_chord` at `c_x = 1, c_w = 1`!
    have harg_x1 : (z_x 1).arg = L_x := by
      simp only [z_x, sub_self, zero_smul, one_smul, zero_add]
      exact arg_polar_Ioo hrx (by linarith only [dist_nonneg (x := α_a) (y := α_x), pi_pos])
        (hLx_le.trans (by linarith only [pi_pos]))
    have harg_w1 : (z_w 1).arg = L_w := by
      simp only [z_w, sub_self, zero_smul, one_smul, zero_add]
      exact arg_polar_Ioo hrw (by linarith only [dist_nonneg (x := α_a) (y := α_w), pi_pos])
        (hLw_le.trans (by linarith only [pi_pos]))
    have hnorm_x1 : ‖z_x 1‖ = r_x := by
      simp only [z_x, sub_self, zero_smul, one_smul, zero_add]; exact norm_polar_pos hrx.le
    have hnorm_w1 : ‖z_w 1‖ = r_w := by
      simp only [z_w, sub_self, zero_smul, one_smul, zero_add]; exact norm_polar_pos hrw.le
    let z₀ : ℂ := polar (-θ_x) r_x
    let z₁ : ℂ := polar θ_w r_w
    let z_c : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z₁
    let γ : ℝ → PhysicalCone Γ := fun t ↦ rayPoint (ρ (z_c t).arg) ‖z_c t‖
    have hγ0 : γ 0 = rayPoint α_x r_x := by
      dsimp only [γ, z_c]
      rw [sub_zero, one_smul, zero_smul, add_zero]
      dsimp only [z₀]
      rw [arg_polar_Ioo hrx (by linarith only [hθx_le, pi_pos]) (by linarith only [hθx0, pi_pos]),
        norm_polar_pos hrx.le, hρ_start]
    have hγ1 : γ 1 = rayPoint α_w r_w := by
      dsimp only [γ, z_c]
      rw [sub_self, zero_smul, one_smul, zero_add]
      dsimp only [z₁]
      rw [arg_polar_Ioo hrw (by linarith only [hθw0, pi_pos]) (by linarith only [hθw_le, pi_pos]),
        norm_polar_pos hrw.le, hρ_end]
    have hD : dist (rayPoint α_x r_x) (rayPoint α_w r_w) ≤ ‖z₀ - z₁‖ := by
      rw [← sq_le_sq₀ dist_nonneg (norm_nonneg _), dist_sq_rayPoint α_x α_w hrx.le hrw.le]
      have hdist_le : dist α_x α_w ≤ θ_x + θ_w := by
        rw [← hρ_start, ← hρ_end]
        have := hρ_lip (-θ_x) ⟨le_rfl, by linarith only [hsum_pos]⟩ θ_w ⟨by linarith only [hsum_pos], le_rfl⟩
        rwa [show -θ_x - θ_w = -(θ_x + θ_w) by ring, abs_neg, abs_of_pos hsum_pos] at this
      have hcos_ge : cos (θ_x + θ_w) ≤ cos (min π (dist α_x α_w)) :=
        antitoneOn_cos ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
          ⟨hsum_pos.le, hsum_lt.le⟩ ((min_le_right _ _).trans hdist_le)
      have hz01_sq : ‖z₀ - z₁‖ ^ 2 = r_x ^ 2 + r_w ^ 2 - 2 * r_x * r_w * cos (θ_x + θ_w) := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        simp only [z₀, z₁, polar, cos_neg, sin_neg]
        have hsc1 := sin_sq_add_cos_sq θ_x; have hsc2 := sin_sq_add_cos_sq θ_w
        rw [cos_add]
        calc (r_x * cos θ_x - r_w * cos θ_w) * (r_x * cos θ_x - r_w * cos θ_w) +
              (r_x * -sin θ_x - r_w * sin θ_w) * (r_x * -sin θ_x - r_w * sin θ_w)
            = r_x ^ 2 * (sin θ_x ^ 2 + cos θ_x ^ 2) + r_w ^ 2 * (sin θ_w ^ 2 + cos θ_w ^ 2) -
              2 * r_x * r_w * (cos θ_x * cos θ_w - sin θ_x * sin θ_w) := by ring
          _ = r_x ^ 2 + r_w ^ 2 - 2 * r_x * r_w * (cos θ_x * cos θ_w - sin θ_x * sin θ_w) := by
              rw [hsc1, hsc2, mul_one, mul_one]
      rw [hz01_sq]
      have hmul := mul_le_mul_of_nonneg_left hcos_ge (show 0 ≤ 2 * r_x * r_w by positivity)
      linarith only [hmul]
    have hrad_sec : ∀ t ∈ Icc (0 : ℝ) 1,
        radius (γ t) ^ 2 =
          (1 - t) * radius (rayPoint α_x r_x) ^ 2 + t * radius (rayPoint α_w r_w) ^ 2 -
            t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
      intro t _
      rw [radius_rayPoint' _ (norm_nonneg _), radius_rayPoint' α_x hrx.le, radius_rayPoint' α_w hrw.le]
      have h0 : ‖z₀‖ = r_x := norm_polar_pos hrx.le
      have h1 : ‖z₁‖ = r_w := norm_polar_pos hrw.le
      rw [← h0, ← h1]
      simp only [z_c, Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
      ring
    have hcat_sec : ∀ t ∈ Icc (0 : ℝ) 1,
        dist (rayPoint α_a r_a) (γ t) ^ 2 ≤
          (1 - t) * dist (rayPoint α_a r_a) (rayPoint α_x r_x) ^ 2 +
            t * dist (rayPoint α_a r_a) (rayPoint α_w r_w) ^ 2 -
            t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
      intro t ht
      have hcat := cone_model_cat0_sector hra.le hs0 z₀ z₁ ht
      have hzc_arg : (z_c t).arg ∈ Icc (-θ_x) θ_w := by
        have hcos_h : 0 < cos ((θ_x + θ_w) / 2) :=
          cos_pos_of_mem_Ioo ⟨by linarith only [hsum_pos, pi_pos], by linarith only [hsum_lt]⟩
        set ε₀ := (min r_x r_w / 2) * cos ((θ_x + θ_w) / 2)
        have hε₀ : 0 < ε₀ := mul_pos (half_pos (lt_min hrx hrw)) hcos_h
        have hε₀_le : ∀ {r : ℝ}, min r_x r_w ≤ r → ε₀ ≤ r * cos ((θ_x + θ_w) / 2) := fun hr ↦
          mul_le_mul_of_nonneg_right (by linarith only [hr, lt_min hrx hrw]) hcos_h.le
        have hz0W : z₀ ∈ truncatedSector θ_x θ_w ε₀ :=
          polar_mem_truncatedSector hsum_pos hsum_lt ⟨le_rfl, by linarith only [hsum_pos]⟩ hrx
            (hε₀_le (min_le_left r_x r_w))
        have hz1W : z₁ ∈ truncatedSector θ_x θ_w ε₀ :=
          polar_mem_truncatedSector hsum_pos hsum_lt ⟨by linarith only [hsum_pos], le_rfl⟩ hrw
            (hε₀_le (min_le_right r_x r_w))
        have hztW : z_c t ∈ truncatedSector θ_x θ_w ε₀ :=
          convex_truncatedSector θ_x θ_w ε₀ hz0W hz1W (sub_nonneg.mpr ht.2) ht.1 (by ring)
        exact (mem_truncatedSector_props hθx0 hθx_le hθw0 hθw_le hsum_lt hε₀ hztW).2.2
      have hdist_a_le : dist α_a (ρ (z_c t).arg) ≤ s_star + |(z_c t).arg| := by
        rw [← hηx0]; exact hρ_anchor (z_c t).arg hzc_arg
      have hcos_a : cos (min π (s_star + |(z_c t).arg|)) ≤ cos (min π (dist α_a (ρ (z_c t).arg))) :=
        antitoneOn_cos ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
          ⟨le_min pi_pos.le (by linarith only [hs0, abs_nonneg (z_c t).arg]), min_le_left _ _⟩
          (min_le_min_left π hdist_a_le)
      have hlhs : dist (rayPoint α_a r_a) (γ t) ^ 2 ≤
          ‖z_c t‖ ^ 2 + r_a ^ 2 + 2 * modelCross r_a s_star (z_c t) := by
        rw [dist_sq_rayPoint α_a (ρ (z_c t).arg) hra.le (norm_nonneg _), modelCross]
        have hmul := mul_le_mul_of_nonneg_left hcos_a (show 0 ≤ 2 * r_a * ‖z_c t‖ by positivity)
        linarith only [hmul]
      have hz0_eq : ‖z₀‖ ^ 2 + r_a ^ 2 + 2 * modelCross r_a s_star z₀ =
          dist (rayPoint α_a r_a) (rayPoint α_x r_x) ^ 2 := by
        rw [dist_sq_rayPoint α_a α_x hra.le hrx.le, modelCross, norm_polar_pos hrx.le,
          arg_polar_Ioo hrx (by linarith only [hθx_le, pi_pos]) (by linarith only [hθx0, pi_pos]),
          abs_neg, abs_of_nonneg hθx0, show s_star + θ_x = dist α_a α_x by ring]
        ring
      have hz1_eq : ‖z₁‖ ^ 2 + r_a ^ 2 + 2 * modelCross r_a s_star z₁ =
          dist (rayPoint α_a r_a) (rayPoint α_w r_w) ^ 2 := by
        rw [dist_sq_rayPoint α_a α_w hra.le hrw.le, modelCross, norm_polar_pos hrw.le,
          arg_polar_Ioo hrw (by linarith only [hθw0, pi_pos]) (by linarith only [hθw_le, pi_pos]),
          abs_of_nonneg hθw0, show s_star + θ_w = dist α_a α_w by ring]
        ring
      rw [hz0_eq, hz1_eq] at hcat
      exact hlhs.trans hcat
    have hψ_sec : ∀ t ∈ Icc (0 : ℝ) 1,
        ψ (γ t) ≤ (((1 - t) * hx_val + t * hw_val : ℝ) : EReal) := by
      intro t ht
      have hres := hstrict_chord ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩
        (by rw [harg_x1]; exact hs_Lx) (by rw [harg_w1]; exact hs_Lw)
        (by rw [harg_x1, harg_w1]; exact hsum_pos) (by rw [harg_x1, harg_w1]; exact hsum_lt) t ht
      simpa only [harg_x1, harg_w1, hnorm_x1, hnorm_w1, sub_self, zero_mul, one_mul, zero_add] using hres
    exact jointComparison_of_model_bounds hbot hx hw hD hγ0 hγ1 hrad_sec hcat_sec hψ_sec

/-- **Proposition (*The acute diameter bound*, `ArclengthGraph` form):**
Restates `FiniteMetricLink.acuteDiameter_jointComparison` for any `ArclengthGraph Γ`
(via `ArclengthGraph.exists_short_presentation`). -/
theorem ArclengthGraph.acuteDiameter_jointComparison (G : ArclengthGraph Γ)
    (hdiam : ∀ u v : Γ, dist u v ≤ π / 2)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    {a x w : PhysicalCone Γ} (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  obtain ⟨H, _, _⟩ := G.exists_short_presentation pi_pos
  exact H.acuteDiameter_jointComparison hdiam hbot hlsc hconv ha hx hw

end CurvatureSign.GraphCone
