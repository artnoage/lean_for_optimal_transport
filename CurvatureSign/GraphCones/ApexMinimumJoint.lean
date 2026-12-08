module

public import CurvatureSign.GraphCones.ModelTripod

/-!
# Local-isometry sector convexity and Corollary (An apex minimum)

Formalizes Corollary *An apex minimum* (Section `s:link`):
on any finite connected metric-graph cone `PhysicalCone Γ` (`FiniteMetricLink Γ` or
`ArclengthGraph Γ`), an everywhere-finite lower semicontinuous weakly geodesically `λ`-convex
energy whose shifted energy `φ - (λ/2) r²` attains its minimum at `apex` satisfies the
AGS joint comparison `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w` for all
`a, x, w`.

Also exports the reusable convex-subset form `FiniteMetricLink.apexMinimum_jointComparison_of_dom`
and `FiniteMetricLink.convex_along_localIsometry_sector`, which are shared directly by the
doubled-square proposition (`CurvatureSign.GraphCones.DoubledSquare`).

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec5 EVIPaper.PhysicalCone
open MetricFlows

variable {Γ : Type*} [MetricSpace Γ]

private theorem radius_pos_of_ne_apex {p : PhysicalCone Γ} (hp : p ≠ apex) : 0 < radius p := by
  rwa [← dist_apex_right, dist_pos]

omit [MetricSpace Γ] in
private theorem scale_rayPoint (u : Γ) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    scale a (rayPoint u r) = rayPoint u (a * r) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp [rayPoint]
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp [rayPoint]
  simp only [rayPoint, unitLift, scale_positive hr_pos, scale_positive ha_pos,
    scale_positive (mul_pos ha_pos hr_pos)]
  congr 1
  ext
  · rfl
  · simp

private theorem polar_eq_mul_exp (θ r : ℝ) :
    polar θ r = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  apply Complex.ext <;>
    simp [polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

private theorem arg_polar_Ioc {θ r : ℝ} (hr : 0 < r) (h1 : -π < θ) (h2 : θ ≤ π) :
    (polar θ r).arg = θ := by
  rw [polar_eq_mul_exp, Complex.arg_real_mul _ hr, Complex.exp_mul_I]
  exact Complex.arg_cos_add_sin_mul_I ⟨h1, h2⟩

/-! ### Helper: uniqueness of geodesics from `apex` -/

/-- Every cone geodesic from `apex` to `w` is the radial segment `t ↦ scale t w`. -/
theorem cone_apex_geodesic_unique (w : PhysicalCone Γ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ apex w) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = scale t w := by
  intro t ht
  by_cases hw : w = apex
  · subst hw
    have h0 : dist apex (γ t) = 0 := by
      have := hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
      rw [hγ.2.1, hγ.2.2, dist_self, mul_zero] at this
      exact this
    rw [scale_apex]
    exact (dist_eq_zero.mp h0).symm
  have hrw : 0 < radius w := radius_pos_of_ne_apex hw
  have hrad_t : radius (γ t) = t * radius w := by
    have := hγ.1.dist_eq 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [hγ.2.1, hγ.2.2, dist_apex_left, dist_apex_left,
      abs_of_nonneg (sub_nonneg.mpr ht.1), sub_zero] at this
    exact this
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [scale_zero, hγ.2.1]
  have hrt_pos : 0 < radius (γ t) := hrad_t ▸ mul_pos ht_pos hrw
  rcases isEmpty_or_nonempty Γ with hempty | ⟨⟨o⟩⟩
  · exfalso
    rcases w with ⟨u | ⟨x, _⟩⟩
    · exact hw rfl
    · exact hempty.false x
  let α := baseWithDefault o w
  let θ := baseWithDefault o (γ t)
  have hw_eq : w = rayPoint α (radius w) := (rayPoint_coords o w).symm
  have hγt_eq : γ t = rayPoint θ (radius (γ t)) := (rayPoint_coords o (γ t)).symm
  have hdist : dist (γ t) w = (1 - t) * radius w := by
    have := hγ.1.dist_eq t ht 1 ⟨zero_le_one, le_rfl⟩
    rw [hγ.2.1, hγ.2.2, dist_apex_left, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
    exact this
  have hsq : dist (γ t) w ^ 2 =
      radius (γ t) ^ 2 + radius w ^ 2 - 2 * radius (γ t) * radius w * cos (min π (dist θ α)) := by
    conv_lhs => rw [hγt_eq, hw_eq]
    exact dist_sq_rayPoint θ α hrt_pos.le hrw.le
  rw [hdist, hrad_t] at hsq
  have hcos1 : cos (min π (dist θ α)) = 1 := by
    have hpos : 0 < 2 * (t * radius w) * radius w := by positivity
    nlinarith only [hsq, hpos]
  have hmin0 : min π (dist θ α) = 0 :=
    strictAntiOn_cos.injOn ⟨le_min pi_pos.le dist_nonneg, min_le_left _ _⟩
      ⟨le_rfl, pi_pos.le⟩ (hcos1.trans cos_zero.symm)
  have hd0 : dist θ α = 0 := by
    rcases le_total π (dist θ α) with h | h
    · rw [min_eq_left h] at hmin0; linarith only [hmin0, pi_pos]
    · rwa [min_eq_right h] at hmin0
  have hθα : θ = α := dist_eq_zero.mp hd0
  rw [hγt_eq, hrad_t, hθα]
  conv_rhs => rw [hw_eq]
  rw [scale_rayPoint α ht_pos.le hrw.le]

/-- Every cone geodesic from `x` to `apex` is `t ↦ scale (1 - t) x`. -/
theorem cone_to_apex_geodesic_unique (x : PhysicalCone Γ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ x apex) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ t = scale (1 - t) x := by
  let rev : ℝ → PhysicalCone Γ := fun s ↦ γ (1 - s)
  have hrev : IsGeodesicBetween rev apex x := by
    refine ⟨⟨fun a ha b hb ↦ ?_⟩, by simpa [rev] using hγ.2.2, by simpa [rev] using hγ.2.1⟩
    have ha' : 1 - a ∈ Icc 0 1 := ⟨sub_nonneg.mpr ha.2, sub_le_self _ ha.1⟩
    have hb' : 1 - b ∈ Icc 0 1 := ⟨sub_nonneg.mpr hb.2, sub_le_self _ hb.1⟩
    simp only [rev, sub_zero, sub_self]
    rw [hγ.1.dist_eq (1 - a) ha' (1 - b) hb', dist_comm (γ 1) (γ 0),
      show (1 - b) - (1 - a) = a - b by ring, abs_sub_comm]
  intro t ht
  have h := cone_apex_geodesic_unique x hrev (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  simpa only [rev, sub_sub_cancel] using h

/-! ### Convexity along a positive-radius local-isometry sector chord -/

/-- **Local-isometry sector convexity:** if `ρ : [a, b] → Γ` (`0 < b - a < π`) is a local
isometry in `G : FiniteMetricLink Γ`, `ψ : PhysicalCone Γ → EReal` is `NeverBot` and
`MSConvex ψ 0`, and `z₀, z₁ ∈ closedSector (b - a)` are connected by a straight segment
`z(t) = (1 - t) • z₀ + t • z₁` that avoids `0` and maps into `dom ψ`, then
`t ↦ (ψ (rayPoint (ρ (a + (z t).arg)) ‖z t‖)).toReal` is convex on `[0, 1]`. -/
theorem FiniteMetricLink.convex_along_localIsometry_sector (G : FiniteMetricLink Γ)
    {a b : ℝ} (hab : a < b) (hba_π : b - a < π)
    {ρ : ℝ → Γ}
    (hloc_iso : ∀ u ∈ Icc a b, ∃ ε > 0,
      ∀ u₁ ∈ Icc a b ∩ Ioo (u - ε) (u + ε), ∀ u₂ ∈ Icc a b ∩ Ioo (u - ε) (u + ε),
        dist (ρ u₁) (ρ u₂) = |u₁ - u₂|)
    {ψ : PhysicalCone Γ → EReal} (hbot : NeverBot ψ) (hconv : MSConvex ψ 0)
    {z₀ z₁ : ℂ} (hz₀ : z₀ ∈ closedSector (b - a)) (hz₁ : z₁ ∈ closedSector (b - a))
    (hne0 : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • z₀ + t • z₁ ≠ 0)
    (hdom : ∀ t ∈ Icc (0 : ℝ) 1,
      let z := (1 - t) • z₀ + t • z₁
      rayPoint (ρ (a + z.arg)) ‖z‖ ∈ dom ψ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t ↦
      let z := (1 - t) • z₀ + t • z₁
      (ψ (rayPoint (ρ (a + z.arg)) ‖z‖)).toReal) := by
  obtain ⟨δ, hδ_pos, hδ_lt, hvert, _⟩ := G.exists_short_unique_radius
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let z : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z₁
  let γ : ℝ → PhysicalCone Γ := fun t ↦ rayPoint (ρ (a + (z t).arg)) ‖z t‖
  have hz_mem (t : ℝ) (ht : t ∈ Icc 0 1) : z t ∈ closedSector (b - a) :=
    convex_closedSector (b - a) hz₀ hz₁ (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hz_arg_mem (t : ℝ) (ht : t ∈ Icc 0 1) : a + (z t).arg ∈ Icc a b := by
    have h := arg_mem_of_mem_closedSector hba_pos (hz_mem t ht)
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hz_cont : Continuous z := by
    dsimp only [z]; fun_prop
  apply convexOn_of_locally_convexOn
  intro t₀ ht₀
  have hz₀_ne : z t₀ ≠ 0 := hne0 t₀ ht₀
  have hr₀_pos : 0 < ‖z t₀‖ := norm_pos_iff.mpr hz₀_ne
  set u₀ := a + (z t₀).arg
  obtain ⟨ε_u, hεu_pos, hεu_iso⟩ := hloc_iso u₀ (hz_arg_mem t₀ ht₀)
  let δ_u := min (ε_u / 2) (δ / 3)
  have hδu_pos : 0 < δ_u := lt_min (half_pos hεu_pos) (by positivity)
  -- Local continuity of `t ↦ z t`, `t ↦ (z t).arg`, `t ↦ ‖z t‖` at `t₀`
  -- Note `arg` is continuous at `z t₀` since `z t₀ ∉ (-∞, 0]` (`(z t₀).arg ∈ [0, b - a] ⊆ [0, π)`)!
  have harg_cont : ContinuousAt (fun t ↦ (z t).arg) t₀ := by
    have hslit : z t₀ ∈ Complex.slitPlane := by
      have ha := arg_mem_of_mem_closedSector hba_pos (hz_mem t₀ ht₀)
      rw [Complex.mem_slitPlane_iff]
      rcases ha.1.eq_or_lt with h0 | hpos
      · left
        have hre : (z t₀).re = ‖z t₀‖ * cos (z t₀).arg := (Complex.norm_mul_cos_arg _).symm
        rw [hre, ← h0, cos_zero, mul_one]; exact hr₀_pos
      · right
        have him : (z t₀).im = ‖z t₀‖ * sin (z t₀).arg := (Complex.norm_mul_sin_arg _).symm
        rw [him]
        exact (mul_pos hr₀_pos (sin_pos_of_pos_of_lt_pi hpos (ha.2.trans_lt hba_π))).ne'
    exact (Complex.continuousAt_arg hslit).comp hz_cont.continuousAt
  have hnorm_cont : ContinuousAt (fun t ↦ ‖z t‖) t₀ := continuous_norm.continuousAt.comp hz_cont.continuousAt
  -- Pick `ε_t > 0` so for `t ∈ (t₀ - ε_t, t₀ + ε_t) ∩ [0, 1]`:
  -- (i) `|(z t).arg - (z t₀).arg| < δ_u`,
  -- (ii) `‖z t‖ > ‖z t₀‖ / 2`,
  -- (iii) `‖z t - z t₀‖ < ‖z t₀‖ / 8` (so pairwise distances `< ‖z t₀‖ / 4 < min ‖z t₁‖ ‖z t₂‖ / 2`!).
  obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp harg_cont δ_u hδu_pos
  obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp hnorm_cont (‖z t₀‖ / 2) (half_pos hr₀_pos)
  obtain ⟨ε₃, hε₃_pos, hε₃⟩ := Metric.continuousAt_iff.mp hz_cont.continuousAt (‖z t₀‖ / 8) (by positivity)
  let ε_t := min (min ε₁ ε₂) ε₃
  have hεt_pos : 0 < ε_t := lt_min (lt_min hε₁_pos hε₂_pos) hε₃_pos
  refine ⟨ε_t, hεt_pos, ?_⟩
  -- Define the local closed subinterval `[a', b'] ⊆ [a, b]` around `u₀` of width `< δ`!
  let a' := max a (u₀ - δ_u)
  let b' := min b (u₀ + δ_u)
  have ha'b' : a' < b' := by
    have h1 : a ≤ u₀ := (hz_arg_mem t₀ ht₀).1
    have h2 : u₀ ≤ b := (hz_arg_mem t₀ ht₀).2
    simp only [a', b', lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith only [h2, hδu_pos]⟩, ⟨by linarith only [h1, hδu_pos], by linarith only [hδu_pos]⟩⟩
  have hb'a'_lt : b' - a' < δ := by
    have h1 : b' ≤ u₀ + δ_u := min_le_right _ _
    have h2 : u₀ - δ_u ≤ a' := le_max_right _ _
    have h3 : δ_u ≤ δ / 3 := min_le_right _ _
    linarith only [h1, h2, h3, hδ_pos]
  have hρ_loc : ∀ v₁ ∈ Icc a' b', ∀ v₂ ∈ Icc a' b', dist (ρ v₁) (ρ v₂) = |v₁ - v₂| := by
    intro v₁ hv₁ v₂ hv₂
    have hsub (v : ℝ) (hv : v ∈ Icc a' b') : v ∈ Icc a b ∩ Ioo (u₀ - ε_u) (u₀ + ε_u) := by
      have hδu_le : δ_u ≤ ε_u / 2 := min_le_left _ _
      exact ⟨⟨(le_max_left _ _).trans hv.1, hv.2.trans (min_le_left _ _)⟩,
        by linarith only [le_max_right a (u₀ - δ_u), hv.1, hδu_le, hεu_pos],
        by linarith only [min_le_right b (u₀ + δ_u), hv.2, hδu_le, hεu_pos]⟩
    exact hεu_iso v₁ (hsub v₁ hv₁) v₂ (hsub v₂ hv₂)
  -- Show convexity of `t ↦ (ψ (γ t)).toReal` on `I := Icc 0 1 ∩ Ioo (t₀ - ε_t) (t₀ + ε_t)`!
  refine ⟨(convex_Icc 0 1).inter (convex_Ioo _ _), fun t₁ ht₁ t₂ ht₂ α β hα hβ hαβ ↦ ?_⟩
  simp only [smul_eq_mul]
  let t := α * t₁ + β * t₂
  have ht_Icc : t ∈ Icc 0 1 := convex_Icc 0 1 ht₁.1 ht₂.1 hα hβ hαβ
  have ht₁_arg : a + (z t₁).arg ∈ Icc a' b' := by
    have hd : |(z t₁).arg - (z t₀).arg| < δ_u := by
      have h := hε₁ (show dist t₁ t₀ < ε₁ by
        rw [Real.dist_eq, abs_lt]
        have hle : ε_t ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
        exact ⟨by linarith only [ht₁.2.1, hle], by linarith only [ht₁.2.2, hle]⟩)
      simpa only [Real.dist_eq] using h
    have hab1 := hz_arg_mem t₁ ht₁.1
    rw [abs_lt] at hd
    exact ⟨max_le hab1.1 (by dsimp [u₀]; linarith only [hd.1]),
      le_min hab1.2 (by dsimp [u₀]; linarith only [hd.2])⟩
  have ht₂_arg : a + (z t₂).arg ∈ Icc a' b' := by
    have hd : |(z t₂).arg - (z t₀).arg| < δ_u := by
      have h := hε₁ (show dist t₂ t₀ < ε₁ by
        rw [Real.dist_eq, abs_lt]
        have hle : ε_t ≤ ε₁ := (min_le_left _ _).trans (min_le_left _ _)
        exact ⟨by linarith only [ht₂.2.1, hle], by linarith only [ht₂.2.2, hle]⟩)
      simpa only [Real.dist_eq] using h
    have hab2 := hz_arg_mem t₂ ht₂.1
    rw [abs_lt] at hd
    exact ⟨max_le hab2.1 (by dsimp [u₀]; linarith only [hd.1]),
      le_min hab2.2 (by dsimp [u₀]; linarith only [hd.2])⟩
  have hr₁_lo : ‖z t₀‖ / 2 < ‖z t₁‖ := by
    have h := hε₂ (show dist t₁ t₀ < ε₂ by
      rw [Real.dist_eq, abs_lt]
      have hle : ε_t ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith only [ht₁.2.1, hle], by linarith only [ht₁.2.2, hle]⟩)
    rw [Real.dist_eq, abs_lt] at h; linarith only [h.1]
  have hr₂_lo : ‖z t₀‖ / 2 < ‖z t₂‖ := by
    have h := hε₂ (show dist t₂ t₀ < ε₂ by
      rw [Real.dist_eq, abs_lt]
      have hle : ε_t ≤ ε₂ := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith only [ht₂.2.1, hle], by linarith only [ht₂.2.2, hle]⟩)
    rw [Real.dist_eq, abs_lt] at h; linarith only [h.1]
  have hr₁_pos : 0 < ‖z t₁‖ := lt_trans (half_pos hr₀_pos) hr₁_lo
  have hr₂_pos : 0 < ‖z t₂‖ := lt_trans (half_pos hr₀_pos) hr₂_lo
  have hdist12_lt : dist (γ t₁) (γ t₂) < min ‖z t₁‖ ‖z t₂‖ / 2 := by
    have h1 : ‖z t₁ - z t₀‖ < ‖z t₀‖ / 8 := by
      have h := hε₃ (show dist t₁ t₀ < ε₃ by
        rw [Real.dist_eq, abs_lt]
        have hle : ε_t ≤ ε₃ := min_le_right _ _
        exact ⟨by linarith only [ht₁.2.1, hle], by linarith only [ht₁.2.2, hle]⟩)
      simpa only [dist_eq_norm] using h
    have h2 : ‖z t₂ - z t₀‖ < ‖z t₀‖ / 8 := by
      have h := hε₃ (show dist t₂ t₀ < ε₃ by
        rw [Real.dist_eq, abs_lt]
        have hle : ε_t ≤ ε₃ := min_le_right _ _
        exact ⟨by linarith only [ht₂.2.1, hle], by linarith only [ht₂.2.2, hle]⟩)
      simpa only [dist_eq_norm] using h
    have hnorm12 : ‖z t₁ - z t₂‖ < ‖z t₀‖ / 4 := by
      have htri : ‖z t₁ - z t₂‖ ≤ ‖z t₁ - z t₀‖ + ‖z t₀ - z t₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (z t₁ - z t₀) (z t₀ - z t₂)
      rw [norm_sub_rev (z t₀) (z t₂)] at htri
      linarith only [htri, h1, h2]
    have hdeq : dist (γ t₁) (γ t₂) = ‖z t₁ - z t₂‖ := by
      apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
      rw [dist_sq_rayPoint _ _ hr₁_pos.le hr₂_pos.le, hρ_loc _ ht₁_arg _ ht₂_arg,
        show a + (z t₁).arg - (a + (z t₂).arg) = (z t₁).arg - (z t₂).arg by ring,
        min_eq_right (abs_le.mpr ⟨by linarith only [ht₁_arg.1, ht₂_arg.2, hb'a'_lt, hδ_lt, pi_pos],
          by linarith only [ht₁_arg.2, ht₂_arg.1, hb'a'_lt, hδ_lt, pi_pos]⟩), cos_abs]
      have hp := dist_polar_sq (z t₁).arg (z t₂).arg ‖z t₁‖ ‖z t₂‖
      rw [← eq_polar_arg_norm (z t₁), ← eq_polar_arg_norm (z t₂), dist_eq_norm] at hp
      exact hp.symm
    rw [hdeq]
    have hmin : ‖z t₀‖ / 2 < min ‖z t₁‖ ‖z t₂‖ := lt_min hr₁_lo hr₂_lo
    linarith only [hnorm12, hmin]
  -- Pick an `MSConvex ψ 0`-admissible geodesic `η` between `γ t₁` and `γ t₂`!
  obtain ⟨η, hη, hη_cv⟩ := hconv (γ t₁) (hdom t₁ ht₁.1) (γ t₂) (hdom t₂ ht₂.1)
  have huniq := cone_short_geodesic_unique G hδ_lt hvert ha'b' hb'a'_lt hρ_loc
    ht₁_arg ht₂_arg hr₁_pos hr₂_pos hdist12_lt hη
  have hβ_mem : β ∈ Icc (0 : ℝ) 1 := ⟨hβ, by linarith only [hα, hαβ]⟩
  have hηβ := huniq β hβ_mem
  -- Identify `η β = γ t` (rotation invariance by `e^{i (a' - a)}`!)
  have hηβ_eq : η β = γ t := by
    have h1β : 1 - β = α := by linarith only [hαβ]
    rw [h1β] at hηβ
    set w := α • polar (a + (z t₁).arg - a') ‖z t₁‖ + β • polar (a + (z t₂).arg - a') ‖z t₂‖
    -- Note `z t = α • z t₁ + β • z t₂`, and `polar (θ - (a' - a)) r = e^{-i (a' - a)} * polar θ r`!
    have hzt_eq : z t = α • z t₁ + β • z t₂ := by
      dsimp only [z, t]
      have h1 : 1 - (α * t₁ + β * t₂) = α * (1 - t₁) + β * (1 - t₂) := by
        have := congrArg (· * 1) hαβ; linarith only [hαβ]
      rw [h1]
      module
    have hrot (u : ℂ) :
        polar (a + u.arg - a') ‖u‖ = Complex.exp (-(a' - a : ℝ) * Complex.I) * u := by
      have hu_eq : u = polar u.arg ‖u‖ := eq_polar_arg_norm u
      conv_rhs => rw [hu_eq]
      rw [polar_eq_mul_exp, polar_eq_mul_exp,
        ← mul_assoc, mul_comm (Complex.exp _) (‖u‖ : ℂ), mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hw_eq : w = Complex.exp (-(a' - a : ℝ) * Complex.I) * z t := by
      dsimp only [w]
      rw [hrot (z t₁), hrot (z t₂), hzt_eq]
      simp only [Complex.real_smul]
      ring
    have hexp_norm : ‖Complex.exp (-(a' - a : ℝ) * Complex.I)‖ = 1 := by
      rw [show -(a' - a : ℝ) * Complex.I = ((-(a' - a) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    have hw_norm : ‖w‖ = ‖z t‖ := by rw [hw_eq, norm_mul, hexp_norm, one_mul]
    have hw_mem : w ∈ closedSector (b' - a') := by
      have hb'a'_π : b' - a' < π := by linarith only [hb'a'_lt, hδ_lt, pi_pos]
      exact convex_closedSector (b' - a')
        (polar_mem_closedSector hb'a'_π.le hr₁_pos.le ⟨sub_nonneg.mpr ht₁_arg.1, sub_le_sub_right ht₁_arg.2 a'⟩)
        (polar_mem_closedSector hb'a'_π.le hr₂_pos.le ⟨sub_nonneg.mpr ht₂_arg.1, sub_le_sub_right ht₂_arg.2 a'⟩)
        hα hβ hαβ
    have hw_arg_mem : w.arg ∈ Icc 0 (b' - a') := arg_mem_of_mem_closedSector (sub_pos.mpr ha'b') hw_mem
    have hzt_arg_mem : (z t).arg ∈ Icc 0 (b - a) := arg_mem_of_mem_closedSector hba_pos (hz_mem t ht_Icc)
    have harg_eq : a' + w.arg = a + (z t).arg := by
      have hzt_ne : z t ≠ 0 := hne0 t ht_Icc
      have hzt_norm_pos : 0 < ‖z t‖ := norm_pos_iff.mpr hzt_ne
      have hw_polar : w = polar (w.arg) ‖z t‖ := by rw [← hw_norm]; exact eq_polar_arg_norm w
      have hzt_polar : z t = polar (z t).arg ‖z t‖ := eq_polar_arg_norm (z t)
      have hw_eq' : polar w.arg ‖z t‖ = Complex.exp (-(a' - a : ℝ) * Complex.I) * polar (z t).arg ‖z t‖ := by
        rw [← hw_polar, ← hzt_polar]; exact hw_eq
      rw [polar_eq_mul_exp, polar_eq_mul_exp,
        ← mul_assoc, mul_comm (Complex.exp _) (‖z t‖ : ℂ), mul_assoc, ← Complex.exp_add] at hw_eq'
      have hcexp : Complex.exp ((w.arg : ℂ) * Complex.I) =
          Complex.exp (((z t).arg - (a' - a) : ℝ) * Complex.I) := by
        have hnz : (‖z t‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzt_norm_pos.ne'
        have h := mul_left_cancel₀ hnz hw_eq'
        convert h using 2
        push_cast; ring
      -- Take `re` and `im` (cos and sin) and use injectivity on `(-π, π]`!
      have hre : cos w.arg = cos ((z t).arg - (a' - a)) := by
        have := congrArg Complex.re hcexp
        simpa only [Complex.exp_ofReal_mul_I_re] using this
      have him : sin w.arg = sin ((z t).arg - (a' - a)) := by
        have := congrArg Complex.im hcexp
        simpa only [Complex.exp_ofReal_mul_I_im] using this
      have hdiff_mem : (z t).arg - (a' - a) ∈ Ioo (-π) π := by
        have ha'_ge : a ≤ a' := le_max_left _ _
        have ha'_le : a' ≤ b := ha'b'.le.trans (min_le_left _ _)
        exact ⟨by linarith only [hzt_arg_mem.1, ha'_le, hba_π],
          by linarith only [hzt_arg_mem.2, ha'_ge, hba_π]⟩
      have hw_mem_Ioo : w.arg ∈ Ioo (-π) π :=
        ⟨by linarith only [hw_arg_mem.1, pi_pos], by linarith only [hw_arg_mem.2, hb'a'_lt, hδ_lt, pi_pos]⟩
      have hsin_diff : sin (w.arg - ((z t).arg - (a' - a))) = 0 := by
        rw [sin_sub, him, hre]; ring
      have hcos_diff : cos (w.arg - ((z t).arg - (a' - a))) = 1 := by
        rw [cos_sub, hre, him, ← sq, ← sq, cos_sq_add_sin_sq]
      -- Since `|w.arg - ((z t).arg - (a' - a))| < 2 π` and `cos = 1`, the difference must be `0`!
      set d_ang := w.arg - ((z t).arg - (a' - a))
      have hd_lt : |d_ang| < 2 * π := abs_lt.mpr ⟨by linarith only [hw_mem_Ioo.1, hdiff_mem.2],
        by linarith only [hw_mem_Ioo.2, hdiff_mem.1]⟩
      have hd0 : d_ang = 0 := by
        rw [← cos_abs] at hcos_diff
        by_contra hne
        have habs_pos : 0 < |d_ang| := abs_pos.mpr hne
        by_cases hleπ : |d_ang| ≤ π
        · have := strictAntiOn_cos.injOn ⟨habs_pos.le, hleπ⟩ ⟨le_rfl, pi_pos.le⟩
            (hcos_diff.trans cos_zero.symm)
          linarith only [habs_pos, this]
        · push Not at hleπ
          have hwrap : cos (2 * π - |d_ang|) = 1 := by rwa [cos_two_pi_sub]
          have := strictAntiOn_cos.injOn ⟨by linarith only [hd_lt], by linarith only [hleπ]⟩
            ⟨le_rfl, pi_pos.le⟩ (hwrap.trans cos_zero.symm)
          linarith only [hd_lt, this]
      linarith only [hd0]
    rw [hηβ, harg_eq, hw_norm]
  -- Apply `hη_cv` at `β`!
  have hcv := hη_cv (hη.2.1.symm ▸ hdom t₁ ht₁.1) (hη.2.2.symm ▸ hdom t₂ ht₂.1) β hβ_mem
  rw [hη.2.1, hη.2.2, hηβ_eq, show 1 - β = α by linarith only [hαβ]] at hcv
  simp only [zero_div, zero_mul, sub_zero] at hcv
  rw [← EReal.coe_toReal (hdom t ht_Icc).ne (hbot (γ t)), EReal.coe_le_coe_iff] at hcv
  exact hcv

/-! ### Master apex-minimum theorem on any model-chord-closed domain `dom φ` -/

/-- **Apex-minimum joint comparison (reusable domain-closed form):**
On `G : FiniteMetricLink Γ`, let `φ : PhysicalCone Γ → EReal` be `NeverBot`, `MSConvex φ lam`,
with `apex ∈ dom φ` and `∀ y ∈ dom φ, shiftEnergy φ lam apex ≤ shiftEnergy φ lam y`.
For any `a, x, w ∈ dom φ`, suppose that whenever the model tripod chord between `x` and `w`
lies in a positive-radius planar sector (`0 < θ_x + θ_w < π`), its projection stays in `dom φ`
(automatic for everywhere-finite `φ`, and verified on `doubledSquareComplex`).
Then `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w` holds! -/
theorem FiniteMetricLink.apexMinimum_jointComparison_of_dom (G : FiniteMetricLink Γ)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hconv : MSConvex φ lam)
    (hap_dom : apex ∈ dom φ)
    (hmin : ∀ y ∈ dom φ, shiftEnergy φ lam apex ≤ shiftEnergy φ lam y)
    {a x w : PhysicalCone Γ} (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (hsector_dom : ∀ {θ_x θ_w r_x r_w : ℝ}, 0 ≤ θ_x → 0 ≤ θ_w →
      0 < θ_x + θ_w → θ_x + θ_w < π → 0 < r_x → 0 < r_w →
      ∀ {ρ : ℝ → Γ},
      (∀ u ∈ Icc (-θ_x) θ_w, ∃ ε > 0,
        ∀ u₁ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε),
          ∀ u₂ ∈ Icc (-θ_x) θ_w ∩ Ioo (u - ε) (u + ε), dist (ρ u₁) (ρ u₂) = |u₁ - u₂|) →
      rayPoint (ρ (-θ_x)) r_x = x → rayPoint (ρ θ_w) r_w = w →
      ∀ t ∈ Icc (0 : ℝ) 1,
        let z := (1 - t) • polar 0 r_x + t • polar (θ_x + θ_w) r_w
        rayPoint (ρ (-θ_x + z.arg)) ‖z‖ ∈ dom φ) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  have hψ_bot : NeverBot (shiftEnergy φ lam) := shiftEnergy_neverBot hbot lam
  have hψ_conv : MSConvex (shiftEnergy φ lam) 0 := shiftEnergy_msConvex hbot hconv
  -- Case 1: `a = apex`
  by_cases ha_ap : a = apex
  · subst ha_ap
    obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv x (shiftEnergy_mem_dom.mpr hx) w (shiftEnergy_mem_dom.mpr hw)
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ by
        rw [dist_apex_left, dist_apex_left, dist_apex_left]
        exact le_of_eq (by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht))
      (fun t ht ↦ ?_)
    have h := hγ_cv (hγ.2.1.symm ▸ shiftEnergy_mem_dom.mpr hx) (hγ.2.2.symm ▸ shiftEnergy_mem_dom.mpr hw) t ht
    simpa only [hγ.2.1, hγ.2.2, zero_div, zero_mul, sub_zero] using h
  -- Case 2: `x = apex`
  by_cases hx_ap : x = apex
  · subst hx_ap
    obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv apex (shiftEnergy_mem_dom.mpr hx) w (shiftEnergy_mem_dom.mpr hw)
    have huniq := cone_apex_geodesic_unique w hγ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · -- Along `γ t = scale t w`, `dist a (scale t w) ^ 2` is an exact quadratic in `t`!
      rw [huniq t ht, dist_apex_right]
      rcases isEmpty_or_nonempty Γ with hempty | ⟨⟨o⟩⟩
      · exfalso
        rcases a with ⟨u | ⟨p, _⟩⟩
        · exact ha_ap rfl
        · exact hempty.false p
      have ha_eq : a = rayPoint (baseWithDefault o a) (radius a) := (rayPoint_coords o a).symm
      have hw_eq : w = rayPoint (baseWithDefault o w) (radius w) := (rayPoint_coords o w).symm
      have hscale_eq : scale t w = rayPoint (baseWithDefault o w) (t * radius w) := by
        conv_lhs => rw [hw_eq]
        exact scale_rayPoint _ ht.1 (radius_nonneg w)
      have h1 : dist a (scale t w) ^ 2 =
          radius a ^ 2 + (t * radius w) ^ 2 -
            2 * radius a * (t * radius w) * cos (min π (dist (baseWithDefault o a) (baseWithDefault o w))) := by
        conv_lhs => rw [ha_eq, hscale_eq]
        exact dist_sq_rayPoint _ _ (radius_nonneg a) (mul_nonneg ht.1 (radius_nonneg w))
      have h2 : dist a w ^ 2 =
          radius a ^ 2 + radius w ^ 2 -
            2 * radius a * radius w * cos (min π (dist (baseWithDefault o a) (baseWithDefault o w))) := by
        conv_lhs => rw [ha_eq, hw_eq]
        exact dist_sq_rayPoint _ _ (radius_nonneg a) (radius_nonneg w)
      rw [h1, h2, dist_apex_left]
      exact le_of_eq (by ring)
    · have h := hγ_cv (hγ.2.1.symm ▸ shiftEnergy_mem_dom.mpr hx) (hγ.2.2.symm ▸ shiftEnergy_mem_dom.mpr hw) t ht
      simpa only [hγ.2.1, hγ.2.2, zero_div, zero_mul, sub_zero] using h
  -- Case 3: `w = apex`
  by_cases hw_ap : w = apex
  · subst hw_ap
    obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv x (shiftEnergy_mem_dom.mpr hx) apex (shiftEnergy_mem_dom.mpr hw)
    have huniq := cone_to_apex_geodesic_unique x hγ
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [huniq t ht, dist_apex_right]
      rcases isEmpty_or_nonempty Γ with hempty | ⟨⟨o⟩⟩
      · exfalso
        rcases a with ⟨u | ⟨p, _⟩⟩
        · exact ha_ap rfl
        · exact hempty.false p
      have ha_eq : a = rayPoint (baseWithDefault o a) (radius a) := (rayPoint_coords o a).symm
      have hx_eq : x = rayPoint (baseWithDefault o x) (radius x) := (rayPoint_coords o x).symm
      have hscale_eq : scale (1 - t) x = rayPoint (baseWithDefault o x) ((1 - t) * radius x) := by
        conv_lhs => rw [hx_eq]
        exact scale_rayPoint _ (sub_nonneg.mpr ht.2) (radius_nonneg x)
      have h1 : dist a (scale (1 - t) x) ^ 2 =
          radius a ^ 2 + ((1 - t) * radius x) ^ 2 -
            2 * radius a * ((1 - t) * radius x) * cos (min π (dist (baseWithDefault o a) (baseWithDefault o x))) := by
        conv_lhs => rw [ha_eq, hscale_eq]
        exact dist_sq_rayPoint _ _ (radius_nonneg a) (mul_nonneg (sub_nonneg.mpr ht.2) (radius_nonneg x))
      have h2 : dist a x ^ 2 =
          radius a ^ 2 + radius x ^ 2 -
            2 * radius a * radius x * cos (min π (dist (baseWithDefault o a) (baseWithDefault o x))) := by
        conv_lhs => rw [ha_eq, hx_eq]
        exact dist_sq_rayPoint _ _ (radius_nonneg a) (radius_nonneg x)
      rw [h1, h2, dist_apex_right]
      exact le_of_eq (by ring)
    · have h := hγ_cv (hγ.2.1.symm ▸ shiftEnergy_mem_dom.mpr hx) (hγ.2.2.symm ▸ shiftEnergy_mem_dom.mpr hw) t ht
      simpa only [hγ.2.1, hγ.2.2, zero_div, zero_mul, sub_zero] using h
  -- Case 4: all three points have positive radius!
  have hra : 0 < radius a := radius_pos_of_ne_apex ha_ap
  have hrx : 0 < radius x := radius_pos_of_ne_apex hx_ap
  have hrw : 0 < radius w := radius_pos_of_ne_apex hw_ap
  rcases isEmpty_or_nonempty Γ with hempty | ⟨⟨o⟩⟩
  · exfalso
    rcases a with ⟨u | ⟨p, _⟩⟩
    · exact ha_ap rfl
    · exact hempty.false p
  let α_a := baseWithDefault o a
  let α_x := baseWithDefault o x
  let α_w := baseWithDefault o w
  have ha_eq : a = rayPoint α_a (radius a) := (rayPoint_coords o a).symm
  have hx_eq : x = rayPoint α_x (radius x) := (rayPoint_coords o x).symm
  have hw_eq : w = rayPoint α_w (radius w) := (rayPoint_coords o w).symm
  -- Unit-speed geodesics `η_x` from `α_a` to `α_x` and `η_w` from `α_a` to `α_w`
  let L_x := dist α_a α_x
  let L_w := dist α_a α_w
  obtain ⟨gx, hgx⟩ := G.geodesic.exists_geodesic α_a α_x
  obtain ⟨gw, hgw⟩ := G.geodesic.exists_geodesic α_a α_w
  let η_x : ℝ → Γ := fun s ↦ if L_x = 0 then α_a else gx (s / L_x)
  let η_w : ℝ → Γ := fun s ↦ if L_w = 0 then α_a else gw (s / L_w)
  have hηx_iso : ∀ s ∈ Icc 0 L_x, ∀ t ∈ Icc 0 L_x, dist (η_x s) (η_x t) = |s - t| := by
    intro s hs t ht
    by_cases hL : L_x = 0
    · have hs0 : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
      simp [η_x, hL, hs0, ht0]
    · have hL_pos : 0 < L_x := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
      simp only [η_x, ite_eq_right hL]
      rw [hgx.1.dist_eq (s / L_x) ⟨div_nonneg hs.1 hL_pos.le, (div_le_one hL_pos).mpr hs.2⟩
        (t / L_x) ⟨div_nonneg ht.1 hL_pos.le, (div_le_one hL_pos).mpr ht.2⟩,
        hgx.2.1, hgx.2.2, ← sub_div, abs_div, abs_of_pos hL_pos, div_mul_cancel₀ _ hL_pos.ne', abs_sub_comm]
  have hηw_iso : ∀ s ∈ Icc 0 L_w, ∀ t ∈ Icc 0 L_w, dist (η_w s) (η_w t) = |s - t| := by
    intro s hs t ht
    by_cases hL : L_w = 0
    · have hs0 : s = 0 := le_antisymm (hL ▸ hs.2) hs.1
      have ht0 : t = 0 := le_antisymm (hL ▸ ht.2) ht.1
      simp [η_w, hL, hs0, ht0]
    · have hL_pos : 0 < L_w := lt_of_le_of_ne dist_nonneg (Ne.symm hL)
      simp only [η_w, ite_eq_right hL]
      rw [hgw.1.dist_eq (s / L_w) ⟨div_nonneg hs.1 hL_pos.le, (div_le_one hL_pos).mpr hs.2⟩
        (t / L_w) ⟨div_nonneg ht.1 hL_pos.le, (div_le_one hL_pos).mpr ht.2⟩,
        hgw.2.1, hgw.2.2, ← sub_div, abs_div, abs_of_pos hL_pos, div_mul_cancel₀ _ hL_pos.ne', abs_sub_comm]
  have hηx0 : η_x 0 = α_a := by by_cases hL : L_x = 0 <;> simp [η_x, hL, hgx.2.1]
  have hηw0 : η_w 0 = α_a := by by_cases hL : L_w = 0 <;> simp [η_w, hL, hgw.2.1]
  have hηxL : η_x L_x = α_x := by
    by_cases hL : L_x = 0
    · simp only [η_x, ite_eq_left hL]; exact dist_eq_zero.mp hL
    · simp [η_x, hL, hgx.2.2]
  have hηwL : η_w L_w = α_w := by
    by_cases hL : L_w = 0
    · simp only [η_w, ite_eq_left hL]; exact dist_eq_zero.mp hL
    · simp [η_w, hL, hgw.2.2]
  -- Apply `localIsometry_longest_prefix`
  obtain ⟨s_star, hs_mem, hagree, hloc, hdist_a, hlip⟩ :=
    G.localIsometry_longest_prefix dist_nonneg dist_nonneg hηx_iso hηw_iso (hηx0.trans hηw0.symm)
  let θ_x := L_x - s_star
  let θ_w := L_w - s_star
  have hθx_nn : 0 ≤ θ_x := sub_nonneg.mpr (hs_mem.2.trans (min_le_left _ _))
  have hθw_nn : 0 ≤ θ_w := sub_nonneg.mpr (hs_mem.2.trans (min_le_right _ _))
  let ρ := joinedArc η_x η_w s_star
  have hρ_x : ρ (-θ_x) = α_x := by
    simp only [ρ, joinedArc, ite_eq_left (neg_nonpos.mpr hθx_nn), θ_x, sub_neg_eq_add, add_sub_cancel]
    exact hηxL
  have hρ_w : ρ θ_w = α_w := by
    rcases hθw_nn.eq_or_lt with h0 | hpos
    · have hEq : L_w = s_star := by linarith only [h0]
      simp only [ρ, joinedArc, ← h0, le_refl, ↓reduceIte, sub_zero]
      rw [hagree s_star ⟨hs_mem.1, le_rfl⟩, ← hEq]
      exact hηwL
    · simp only [ρ, joinedArc, ite_eq_right hpos.not_ge, θ_w, add_sub_cancel]
      exact hηwL
  -- Split into three regimes for `θ_x + θ_w`: `= 0`, `∈ (0, π)`, or `≥ π`!
  rcases (add_nonneg hθx_nn hθw_nn).eq_or_lt with hzero | hpos
  · -- Subcase 4a: `θ_x + θ_w = 0`, so `α_x = α_w` (same ray!)
    have hθx0 : θ_x = 0 := by linarith only [hzero, hθx_nn, hθw_nn]
    have hθw0 : θ_w = 0 := by linarith only [hzero, hθx_nn, hθw_nn]
    have hα_eq : α_x = α_w := by rw [← hρ_x, ← hρ_w, hθx0, hθw0, neg_zero]
    obtain ⟨γ, hγ, hγ_cv⟩ := hψ_conv x (shiftEnergy_mem_dom.mpr hx) w (shiftEnergy_mem_dom.mpr hw)
    have hγ' : IsGeodesicBetween γ (rayPoint α_x (radius x)) (rayPoint α_x (radius w)) := by
      rwa [← hx_eq, hα_eq, ← hw_eq]
    have huniq := cone_ray_geodesic_unique hrx hrw hγ'
    refine jointComparison_of_model_bounds hbot hx hw le_rfl hγ.2.1 hγ.2.2
      (fun t ht ↦ by simpa only [hγ.2.1, hγ.2.2] using radius_sq_on_segment hγ.1 ht)
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [huniq t ht]
      have hd_xw : dist x w = |radius x - radius w| := by
        conv_lhs => rw [hx_eq, hw_eq, ← hα_eq]
        simpa only [rayPoint, radius_unitLift, mul_one] using
          dist_scale_same_point hrx.le hrw.le (unitLift α_x)
      have hrt_nn : 0 ≤ (1 - t) * radius x + t * radius w := by nlinarith [ht.1, ht.2, hrx, hrw]
      have h1 : dist a (rayPoint α_x ((1 - t) * radius x + t * radius w)) ^ 2 =
          radius a ^ 2 + ((1 - t) * radius x + t * radius w) ^ 2 -
            2 * radius a * ((1 - t) * radius x + t * radius w) * cos (min π (dist α_a α_x)) := by
        conv_lhs => rw [ha_eq]
        exact dist_sq_rayPoint α_a α_x hra.le hrt_nn
      have h2 : dist a x ^ 2 = radius a ^ 2 + radius x ^ 2 -
          2 * radius a * radius x * cos (min π (dist α_a α_x)) := by
        conv_lhs => rw [ha_eq, hx_eq]
        exact dist_sq_rayPoint α_a α_x hra.le hrx.le
      have h3 : dist a w ^ 2 = radius a ^ 2 + radius w ^ 2 -
          2 * radius a * radius w * cos (min π (dist α_a α_x)) := by
        conv_lhs => rw [ha_eq, hw_eq, ← hα_eq]
        exact dist_sq_rayPoint α_a α_x hra.le hrw.le
      rw [h1, h2, h3, hd_xw, sq_abs]
      exact le_of_eq (by ring)
    · have h := hγ_cv (hγ.2.1.symm ▸ shiftEnergy_mem_dom.mpr hx) (hγ.2.2.symm ▸ shiftEnergy_mem_dom.mpr hw) t ht
      simpa only [hγ.2.1, hγ.2.2, zero_div, zero_mul, sub_zero] using h
  · by_cases hltπ : θ_x + θ_w < π
    · -- Subcase 4b: `0 < θ_x + θ_w < π` (planar sector!)
      let z₀ := polar 0 (radius x)
      let z₁ := polar (θ_x + θ_w) (radius w)
      let z : ℝ → ℂ := fun t ↦ (1 - t) • z₀ + t • z₁
      let D := ‖z₀ - z₁‖
      let γ : ℝ → PhysicalCone Γ := fun t ↦ rayPoint (ρ (-θ_x + (z t).arg)) ‖z t‖
      have hz₀_mem : z₀ ∈ closedSector (θ_x + θ_w) :=
        polar_mem_closedSector hltπ.le hrx.le ⟨le_rfl, hpos.le⟩
      have hz₁_mem : z₁ ∈ closedSector (θ_x + θ_w) :=
        polar_mem_closedSector hltπ.le hrw.le ⟨hpos.le, le_rfl⟩
      have hne0 : ∀ t ∈ Icc (0 : ℝ) 1, z t ≠ 0 := by
        intro t ht hzero_z
        have him : (z t).im = 0 := congrArg Complex.im hzero_z
        have hre : (z t).re = 0 := congrArg Complex.re hzero_z
        have hsin : 0 < sin (θ_x + θ_w) := sin_pos_of_pos_of_lt_pi hpos hltπ
        simp only [z, z₀, z₁, polar, Complex.add_im, Complex.add_re, Complex.real_smul,
          Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, add_zero, sin_zero, cos_zero, mul_one, mul_zero] at him hre
        have ht0 : t = 0 := by nlinarith only [mul_pos hrw hsin, him]
        subst ht0
        linarith only [hre, hrx]
      have hγ0 : γ 0 = x := by
        simp only [γ, z, sub_zero, one_smul, zero_smul, add_zero, z₀, norm_polar _ hrx.le,
          arg_polar hrx le_rfl pi_pos.le, add_zero, hρ_x, ← hx_eq]
      have hγ1 : γ 1 = w := by
        simp only [γ, z, sub_self, zero_smul, one_smul, zero_add, z₁, norm_polar _ hrw.le,
          arg_polar hrw hpos.le hltπ.le, neg_add_cancel_left, hρ_w, ← hw_eq]
      have hD_ge : dist x w ≤ D := by
        have hd_ang : dist α_x α_w ≤ θ_x + θ_w := by
          rw [← hρ_x, ← hρ_w]
          have h := hlip (-θ_x) ⟨le_rfl, by linarith only [hpos]⟩ θ_w ⟨by linarith only [hpos], le_rfl⟩
          rwa [show -θ_x - θ_w = -(θ_x + θ_w) by ring, abs_neg, abs_of_pos hpos] at h
        apply (sq_le_sq₀ dist_nonneg (norm_nonneg _)).mp
        have hxw_sq : dist x w ^ 2 =
            radius x ^ 2 + radius w ^ 2 - 2 * radius x * radius w * cos (min π (dist α_x α_w)) := by
          conv_lhs => rw [hx_eq, hw_eq]
          exact dist_sq_rayPoint α_x α_w hrx.le hrw.le
        have hD_sq : D ^ 2 = radius x ^ 2 + radius w ^ 2 - 2 * radius x * radius w * cos (θ_x + θ_w) := by
          dsimp only [D, z₀, z₁]
          rw [← dist_eq_norm, dist_polar_sq, zero_sub, cos_neg]
        rw [hxw_sq, hD_sq, min_eq_right (hd_ang.trans hltπ.le)]
        have hcos := cos_le_cos_of_nonneg_of_le_pi dist_nonneg hltπ.le hd_ang
        nlinarith only [mul_pos hrx hrw, hcos]
      have hrad : ∀ t ∈ Icc (0 : ℝ) 1,
          radius (γ t) ^ 2 = (1 - t) * radius x ^ 2 + t * radius w ^ 2 - t * (1 - t) * D ^ 2 := by
        intro t _
        have hr_eq : radius (γ t) = ‖z t‖ := by
          simpa only [γ, rayPoint, radius_unitLift, mul_one] using
            radius_scale (norm_nonneg (z t)) (unitLift (ρ (-θ_x + (z t).arg)))
        rw [hr_eq]
        have hnorm_id : ‖(1 - t) • z₀ + t • z₁‖ ^ 2 =
            (1 - t) * ‖z₀‖ ^ 2 + t * ‖z₁‖ ^ 2 - t * (1 - t) * ‖z₀ - z₁‖ ^ 2 := by
          simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
            Complex.sub_re, Complex.sub_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
          ring
        simpa only [z, z₀, z₁, D, norm_polar _ hrx.le, norm_polar _ hrw.le] using hnorm_id
      -- Rotate `z₀, z₁` by `e^{-i θ_x}` to apply `cone_model_cat0_sector`!
      have hcat : ∀ t ∈ Icc (0 : ℝ) 1,
          dist a (γ t) ^ 2 ≤ (1 - t) * dist a x ^ 2 + t * dist a w ^ 2 - t * (1 - t) * D ^ 2 := by
        intro t ht
        let w₀ := polar (-θ_x) (radius x)
        let w₁ := polar θ_w (radius w)
        let wt := (1 - t) • w₀ + t • w₁
        have hrot_eq (s : ℝ) : (1 - s) • w₀ + s • w₁ = Complex.exp (-(θ_x : ℂ) * Complex.I) * z s := by
          have hw0 : w₀ = Complex.exp (-(θ_x : ℂ) * Complex.I) * z₀ := by
            dsimp only [w₀, z₀]
            rw [polar_eq_mul_exp, polar_eq_mul_exp]
            simp only [Complex.ofReal_neg, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
            ring
          have hw1 : w₁ = Complex.exp (-(θ_x : ℂ) * Complex.I) * z₁ := by
            dsimp only [w₁, z₁]
            rw [polar_eq_mul_exp, polar_eq_mul_exp]
            rw [← mul_assoc, mul_comm (Complex.exp _) (radius w : ℂ), mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [hw0, hw1]; dsimp only [z]; simp only [Complex.real_smul]; ring
        have hexp_n : ‖Complex.exp (-(θ_x : ℂ) * Complex.I)‖ = 1 := by
          rw [show -(θ_x : ℂ) * Complex.I = ((-θ_x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        have hwt_norm : ‖wt‖ = ‖z t‖ := by
          dsimp only [wt]; rw [hrot_eq t, norm_mul, hexp_n, one_mul]
        have hw01_norm : ‖w₀ - w₁‖ = D := by
          have hsub : w₀ - w₁ = Complex.exp (-(θ_x : ℂ) * Complex.I) * (z₀ - z₁) := by
            have h0 := hrot_eq 0; have h1 := hrot_eq 1
            simp only [z, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add] at h0 h1
            rw [h0, h1]; ring
          rw [hsub, norm_mul, hexp_n, one_mul]
        have hzt_arg : (z t).arg ∈ Icc 0 (θ_x + θ_w) :=
          arg_mem_of_mem_closedSector hpos (convex_closedSector (θ_x + θ_w) hz₀_mem hz₁_mem
            (sub_nonneg.mpr ht.2) ht.1 (by ring))
        have hwt_arg : wt.arg = -θ_x + (z t).arg := by
          have h1 : wt = polar (-θ_x + (z t).arg) ‖z t‖ := by
            dsimp only [wt]
            rw [hrot_eq t]
            conv_lhs => rw [eq_polar_arg_norm (z t)]
            rw [polar_eq_mul_exp, polar_eq_mul_exp,
              ← mul_assoc, mul_comm (Complex.exp _) (‖z t‖ : ℂ), mul_assoc, ← Complex.exp_add]
            congr 2; push_cast; ring
          rw [h1]
          have hpos_z : 0 < ‖z t‖ := norm_pos_iff.mpr (hne0 t ht)
          exact arg_polar_Ioc hpos_z (by linarith only [hzt_arg.1, hθw_nn, hltπ])
            (by linarith only [hzt_arg.2, hθx_nn, hltπ])
        have hcat_raw := cone_model_cat0_sector hra.le hs_mem.1 w₀ w₁ ht
        -- Identify LHS ≥ `dist a (γ t) ^ 2` and RHS = `(1 - t) dist a x ^ 2 + t dist a w ^ 2 - t (1 - t) D ^ 2`!
        have hlhs : dist a (γ t) ^ 2 ≤ ‖wt‖ ^ 2 + radius a ^ 2 + 2 * modelCross (radius a) s_star wt := by
          have hd1 : dist a (γ t) ^ 2 =
              radius a ^ 2 + ‖z t‖ ^ 2 - 2 * radius a * ‖z t‖ * cos (min π (dist α_a (ρ (-θ_x + (z t).arg)))) := by
            conv_lhs => rw [ha_eq]
            exact dist_sq_rayPoint α_a _ hra.le (norm_nonneg _)
          have hang_le : dist α_a (ρ (-θ_x + (z t).arg)) ≤ s_star + |-θ_x + (z t).arg| := by
            rw [← hηx0]
            exact hdist_a (-θ_x + (z t).arg) ⟨by linarith only [hzt_arg.1], by linarith only [hzt_arg.2]⟩
          have hcos := cos_le_cos_of_nonneg_of_le_pi (le_min pi_pos.le dist_nonneg)
            (min_le_left π _) (min_le_min_left π hang_le)
          rw [hd1, modelCross, hwt_norm, hwt_arg]
          nlinarith only [mul_nonneg hra.le (norm_nonneg (z t)), hcos]
        have hrhs0 : ‖w₀‖ ^ 2 + radius a ^ 2 + 2 * modelCross (radius a) s_star w₀ = dist a x ^ 2 := by
          have hw0_arg : w₀.arg = -θ_x :=
            arg_polar_Ioc hrx (by linarith only [hθw_nn, hltπ]) (by linarith only [hθx_nn, pi_pos])
          have hd_ax : dist a x ^ 2 =
              radius a ^ 2 + radius x ^ 2 - 2 * radius a * radius x * cos (min π L_x) := by
            conv_lhs => rw [ha_eq, hx_eq]
            exact dist_sq_rayPoint α_a α_x hra.le hrx.le
          rw [hd_ax, modelCross, norm_polar _ hrx.le, hw0_arg, abs_neg, abs_of_nonneg hθx_nn,
            show s_star + θ_x = L_x by dsimp [θ_x]; ring]
          ring
        have hrhs1 : ‖w₁‖ ^ 2 + radius a ^ 2 + 2 * modelCross (radius a) s_star w₁ = dist a w ^ 2 := by
          have hw1_arg : w₁.arg = θ_w :=
            arg_polar_Ioc hrw (by linarith only [hθw_nn, pi_pos]) (by linarith only [hθx_nn, hltπ])
          have hd_aw : dist a w ^ 2 =
              radius a ^ 2 + radius w ^ 2 - 2 * radius a * radius w * cos (min π L_w) := by
            conv_lhs => rw [ha_eq, hw_eq]
            exact dist_sq_rayPoint α_a α_w hra.le hrw.le
          rw [hd_aw, modelCross, norm_polar _ hrw.le, hw1_arg, abs_of_nonneg hθw_nn,
            show s_star + θ_w = L_w by dsimp [θ_w]; ring]
          ring
        rw [hrhs0, hrhs1, hw01_norm] at hcat_raw
        exact hlhs.trans hcat_raw
      -- Shifted energy convexity along `γ` via `convex_along_localIsometry_sector`!
      have hdom_γ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ dom (shiftEnergy φ lam) := fun t ht ↦
        shiftEnergy_mem_dom.mpr (hsector_dom hθx_nn hθw_nn hpos hltπ hrx hrw hloc
          (by change rayPoint (ρ (-θ_x)) _ = _; rw [hρ_x, ← hx_eq])
          (by change rayPoint (ρ θ_w) _ = _; rw [hρ_w, ← hw_eq]) t ht)
      have hcv_sec := G.convex_along_localIsometry_sector (a := -θ_x) (b := θ_w)
        (by linarith only [hpos]) (by linarith only [hltπ]) hloc hψ_bot hψ_conv
        (by simpa only [sub_neg_eq_add, add_comm θ_w θ_x] using hz₀_mem)
        (by simpa only [sub_neg_eq_add, add_comm θ_w θ_x] using hz₁_mem)
        hne0 hdom_γ
      refine jointComparison_of_model_bounds hbot hx hw hD_ge hγ0 hγ1 hrad hcat fun t ht ↦ ?_
      have h := hcv_sec.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ (sub_nonneg.mpr ht.2) ht.1 (by ring)
      simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
      have hγt_eq : (shiftEnergy φ lam (γ t)) = ((shiftEnergy φ lam (γ t)).toReal : EReal) :=
        (EReal.coe_toReal (hdom_γ t ht).ne (hψ_bot (γ t))).symm
      rw [hγt_eq, EReal.coe_le_coe_iff]
      have h0_eq : rayPoint (joinedArc η_x η_w s_star (-θ_x + ((1 - (0 : ℝ)) • z₀ + (0 : ℝ) • z₁).arg))
          ‖(1 - (0 : ℝ)) • z₀ + (0 : ℝ) • z₁‖ = x := hγ0
      have h1_eq : rayPoint (joinedArc η_x η_w s_star (-θ_x + ((1 - (1 : ℝ)) • z₀ + (1 : ℝ) • z₁).arg))
          ‖(1 - (1 : ℝ)) • z₀ + (1 : ℝ) • z₁‖ = w := hγ1
      simpa only [γ, ρ, h0_eq, h1_eq] using h
    · -- Subcase 4c: `π ≤ θ_x + θ_w` (apex-crossing chord `x → apex → w`!)
      push Not at hltπ
      let D := radius x + radius w
      let q : ℝ → ℝ := fun t ↦ (1 - t) * (-radius x) + t * radius w
      let γ : ℝ → PhysicalCone Γ := fun t ↦
        if q t ≤ 0 then rayPoint α_x (-q t) else rayPoint α_w (q t)
      have hγ0 : γ 0 = x := by
        simp only [γ, q, sub_zero, one_mul, zero_mul, add_zero,
          ite_eq_left (neg_nonpos.mpr hrx.le), neg_neg, ← hx_eq]
      have hγ1 : γ 1 = w := by
        simp only [γ, q, sub_self, zero_mul, one_mul, zero_add,
          ite_eq_right (not_le.mpr hrw), ← hw_eq]
      have hD_ge : dist x w ≤ D := by
        calc dist x w ≤ dist x apex + dist apex w := dist_triangle _ _ _
          _ = radius x + radius w := by rw [dist_apex_right, dist_apex_left]
      have hrad : ∀ t ∈ Icc (0 : ℝ) 1,
          radius (γ t) ^ 2 = (1 - t) * radius x ^ 2 + t * radius w ^ 2 - t * (1 - t) * D ^ 2 := by
        intro t _
        have hrg : radius (γ t) = |q t| := by
          dsimp only [γ]
          split_ifs with hq
          · rw [abs_of_nonpos hq]
            simpa only [rayPoint, radius_unitLift, mul_one] using
              radius_scale (neg_nonneg.mpr hq) (unitLift α_x)
          · push Not at hq
            rw [abs_of_pos hq]
            simpa only [rayPoint, radius_unitLift, mul_one] using
              radius_scale hq.le (unitLift α_w)
        rw [hrg, sq_abs]; dsimp only [q, D]; ring
      have hcat : ∀ t ∈ Icc (0 : ℝ) 1,
          dist a (γ t) ^ 2 ≤ (1 - t) * dist a x ^ 2 + t * dist a w ^ 2 - t * (1 - t) * D ^ 2 := by
        intro t ht
        have hc := cone_model_cat0_apex hra.le hrx.le hrw.le hs_mem.1 hltπ ht
        have hLx_eq : s_star + θ_x = L_x := by dsimp [θ_x]; ring
        have hLw_eq : s_star + θ_w = L_w := by dsimp [θ_w]; ring
        have hd_ax : dist a x ^ 2 = radius x ^ 2 + radius a ^ 2 -
            2 * radius x * radius a * cos (min π (s_star + θ_x)) := by
          conv_lhs => rw [ha_eq, hx_eq]
          rw [dist_sq_rayPoint α_a α_x hra.le hrx.le, hLx_eq]; ring
        have hd_aw : dist a w ^ 2 = radius w ^ 2 + radius a ^ 2 -
            2 * radius w * radius a * cos (min π (s_star + θ_w)) := by
          conv_lhs => rw [ha_eq, hw_eq]
          rw [dist_sq_rayPoint α_a α_w hra.le hrw.le, hLw_eq]; ring
        have hd_ag : dist a (γ t) ^ 2 = |q t| ^ 2 + radius a ^ 2 -
            2 * |q t| * radius a * cos (min π (if q t ≤ 0 then s_star + θ_x else s_star + θ_w)) := by
          dsimp only [γ]
          split_ifs with hq
          · rw [abs_of_nonpos hq]
            conv_lhs => rw [ha_eq]
            rw [dist_sq_rayPoint α_a α_x hra.le (neg_nonneg.mpr hq), hLx_eq]; ring
          · push Not at hq
            rw [abs_of_pos hq]
            conv_lhs => rw [ha_eq]
            rw [dist_sq_rayPoint α_a α_w hra.le hq.le, hLw_eq]; ring
        rw [hd_ag, hd_ax, hd_aw]
        exact hc
      -- Shifted energy bound along `γ` using `hmin` (`ψ apex ≤ ψ x, ψ w`) and radial convexity!
      have hψ_bound : ∀ t ∈ Icc (0 : ℝ) 1,
          shiftEnergy φ lam (γ t) ≤
            (((1 - t) * (shiftEnergy φ lam x).toReal + t * (shiftEnergy φ lam w).toReal : ℝ) : EReal) := by
        let t_star := radius x / D
        have hD_pos : 0 < D := add_pos hrx hrw
        have hts_pos : 0 < t_star := div_pos hrx hD_pos
        have hts_lt1 : t_star < 1 := (div_lt_one hD_pos).mpr (by dsimp [D]; linarith only [hrw])
        have hmin_x : (shiftEnergy φ lam apex).toReal ≤ (shiftEnergy φ lam x).toReal :=
          EReal.toReal_le_toReal (hmin x hx) (hψ_bot apex) (shiftEnergy_mem_dom.mpr hx).ne
        have hmin_w : (shiftEnergy φ lam apex).toReal ≤ (shiftEnergy φ lam w).toReal :=
          EReal.toReal_le_toReal (hmin w hw) (hψ_bot apex) (shiftEnergy_mem_dom.mpr hw).ne
        obtain ⟨η₁, hη₁, hη₁_cv⟩ := hψ_conv x (shiftEnergy_mem_dom.mpr hx) apex (shiftEnergy_mem_dom.mpr hap_dom)
        obtain ⟨η₂, hη₂, hη₂_cv⟩ := hψ_conv apex (shiftEnergy_mem_dom.mpr hap_dom) w (shiftEnergy_mem_dom.mpr hw)
        have hu₁ := cone_to_apex_geodesic_unique x hη₁
        have hu₂ := cone_apex_geodesic_unique w hη₂
        intro t ht
        by_cases hqt : q t ≤ 0
        · have ht_le : t ≤ t_star := by
            rw [le_div_iff₀ hD_pos]; dsimp only [q, D] at hqt ⊢; nlinarith only [hqt]
          let s := t / t_star
          have hs_mem' : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg ht.1 hts_pos.le, (div_le_one hts_pos).mpr ht_le⟩
          have hγt_eq : γ t = η₁ s := by
            rw [hu₁ s hs_mem']
            simp only [γ, ite_eq_left hqt]
            have hq_eq : -q t = (1 - s) * radius x := by
              dsimp only [q, s, t_star, D]; field_simp [hD_pos.ne', hrx.ne']; ring
            conv_rhs => rw [hx_eq]
            rw [scale_rayPoint α_x (sub_nonneg.mpr hs_mem'.2) hrx.le, hq_eq]
          have hcv1 := hη₁_cv (hη₁.2.1.symm ▸ shiftEnergy_mem_dom.mpr hx)
            (hη₁.2.2.symm ▸ shiftEnergy_mem_dom.mpr hap_dom) s hs_mem'
          rw [hη₁.2.1, hη₁.2.2, ← hγt_eq] at hcv1
          simp only [zero_div, zero_mul, sub_zero] at hcv1
          refine hcv1.trans (EReal.coe_le_coe_iff.mpr ?_)
          have hs_ge_t : t ≤ s := by
            dsimp only [s]; rw [le_div_iff₀ hts_pos]; nlinarith only [ht.1, hts_lt1]
          have h1 : (1 - t) * (shiftEnergy φ lam x).toReal + t * (shiftEnergy φ lam w).toReal -
              ((1 - s) * (shiftEnergy φ lam x).toReal + s * (shiftEnergy φ lam apex).toReal) =
              (s - t) * ((shiftEnergy φ lam x).toReal - (shiftEnergy φ lam apex).toReal) +
              t * ((shiftEnergy φ lam w).toReal - (shiftEnergy φ lam apex).toReal) := by ring
          nlinarith only [h1, hs_ge_t, ht.1, hmin_x, hmin_w]
        · push Not at hqt
          have ht_gt : t_star < t := by
            rw [div_lt_iff₀ hD_pos]; dsimp only [q, D] at hqt ⊢; nlinarith only [hqt]
          let s := (t - t_star) / (1 - t_star)
          have h1ts : 0 < 1 - t_star := sub_pos.mpr hts_lt1
          have hs_mem' : s ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr ht_gt.le) h1ts.le,
            (div_le_one h1ts).mpr (by linarith only [ht.2])⟩
          have hγt_eq : γ t = η₂ s := by
            rw [hu₂ s hs_mem']
            simp only [γ, ite_eq_right hqt.not_ge]
            have hq_eq : q t = s * radius w := by
              have h1ts_eq : 1 - t_star = radius w / D := by
                dsimp only [t_star, D]; field_simp [hD_pos.ne']; ring
              dsimp only [q, s]
              rw [h1ts_eq]
              dsimp only [t_star, D]
              field_simp [hD_pos.ne', hrw.ne']; ring
            conv_rhs => rw [hw_eq]
            rw [scale_rayPoint α_w hs_mem'.1 hrw.le, hq_eq]
          have hcv2 := hη₂_cv (hη₂.2.1.symm ▸ shiftEnergy_mem_dom.mpr hap_dom)
            (hη₂.2.2.symm ▸ shiftEnergy_mem_dom.mpr hw) s hs_mem'
          rw [hη₂.2.1, hη₂.2.2, ← hγt_eq] at hcv2
          simp only [zero_div, zero_mul, sub_zero] at hcv2
          refine hcv2.trans (EReal.coe_le_coe_iff.mpr ?_)
          have hs_le_t : s ≤ t := by
            dsimp only [s]; rw [div_le_iff₀ h1ts]; nlinarith only [ht.2, hts_pos]
          have h1 : (1 - t) * (shiftEnergy φ lam x).toReal + t * (shiftEnergy φ lam w).toReal -
              ((1 - s) * (shiftEnergy φ lam apex).toReal + s * (shiftEnergy φ lam w).toReal) =
              (1 - t) * ((shiftEnergy φ lam x).toReal - (shiftEnergy φ lam apex).toReal) +
              (t - s) * ((shiftEnergy φ lam w).toReal - (shiftEnergy φ lam apex).toReal) := by ring
          nlinarith only [h1, hs_le_t, ht.2, hmin_x, hmin_w]
      exact jointComparison_of_model_bounds hbot hx hw hD_ge hγ0 hγ1 hrad hcat hψ_bound

/-! ### Corollary (Section `s:link`): An apex minimum -/

/-- **Corollary (An apex minimum) on any `FiniteMetricLink Γ`**
(Section `s:link`):
every everywhere-finite, lower semicontinuous, weakly geodesically `λ`-convex energy `φ`
on `PhysicalCone Γ` whose shifted energy `φ - (λ/2) r²` attains its minimum at `apex`
satisfies the AGS joint comparison `JointComparisonOn φ lam {τ | 0 < τ ∧ 0 < 1/τ + lam} a x w`
for all `a, x, w`. -/
theorem FiniteMetricLink.apexMinimum_jointComparison (G : FiniteMetricLink Γ)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hfin : ∀ y, y ∈ dom φ)
    (_hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    (hmin : ∀ y, shiftEnergy φ lam apex ≤ shiftEnergy φ lam y)
    (a x w : PhysicalCone Γ) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w :=
  G.apexMinimum_jointComparison_of_dom hbot hconv (hfin apex) (fun y _ ↦ hmin y)
    (hfin a) (hfin x) (hfin w) (fun {_ _ _ _} _ _ _ _ _ _ {_} _ _ _ _ _ ↦ hfin _)

/-- **Corollary (An apex minimum) on any `ArclengthGraph Γ`**
(Section `s:link`), transferred from the original
arclength graph presentation via `ArclengthGraph.exists_short_presentation`. -/
theorem ArclengthGraph.apexMinimum_jointComparison (G : ArclengthGraph Γ)
    {φ : PhysicalCone Γ → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hfin : ∀ y, y ∈ dom φ)
    (hlsc : LowerSemicontinuous φ) (hconv : MSConvex φ lam)
    (hmin : ∀ y, shiftEnergy φ lam apex ≤ shiftEnergy φ lam y)
    (a x w : PhysicalCone Γ) :
    JointComparisonOn φ lam {τ : ℝ | 0 < τ ∧ 0 < 1 / τ + lam} a x w := by
  obtain ⟨H, _, _⟩ := G.exists_short_presentation pi_pos
  exact H.apexMinimum_jointComparison hbot hfin hlsc hconv hmin a x w

end CurvatureSign.GraphCone
