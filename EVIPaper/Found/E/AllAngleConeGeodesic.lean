module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ShortConeGeodesic
public import EVIPaper.Found.G.ClippedConvexSegment
public import EVIPaper.Found.G.PhysicalChordGeodesic

/-! All-angle physical cone geodesics on convex subdomains. The paths take values
in the cone over the subdomain itself. Selector proof by antigravity, port by codex. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Real MeasureTheory Sec2 Sec3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolate positive rays by the centered polar chord up to angle π and through the apex at larger separations, including π. -/
def allAngleRayEval {Ω : Set E} (hΩ : Convex ℝ Ω) (x y : Ω) (r₀ r₁ t : ℝ) :
    PhysicalCone Ω :=
  if dist x y = 0 then
    scale ((1 - t) * r₀ + t * r₁) (unitLift x)
  else if dist x y < π then
    let w := centeredChord r₀ r₁ (dist x y) t
    let α := (w.arg + dist x y / 2) / dist x y
    scale ‖w‖ (unitLift (clippedConvexSegment hΩ ((x, y), α)))
  else
    if t * (r₀ + r₁) ≤ r₀ then
      scale (r₀ - t * (r₀ + r₁)) (unitLift x)
    else
      scale (t * (r₀ + r₁) - r₀) (unitLift y)

/-- Choose radial creation or destruction at an apex endpoint. -/
def allAngleCore {Ω : Set E} (hΩ : Convex ℝ Ω) (z : PhysicalCone Ω × PhysicalCone Ω) (t : ℝ) :
    PhysicalCone Ω := by
  classical
  exact if z.1 = apex then scale t z.2
  else if z.2 = apex then scale (1 - t) z.1
  else if h : Nonempty Ω then
    allAngleRayEval hΩ (baseWithDefault (Classical.choice h) z.1)
      (baseWithDefault (Classical.choice h) z.2) (radius z.1) (radius z.2) t
  else apex

/-- A single cone evaluation on every pair in a convex subdomain, constant outside unit time. -/
def allAngleInterp {Ω : Set E} (hΩ : Convex ℝ Ω)
    (w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ) : PhysicalCone Ω :=
  if w.2 ≤ 0 then w.1.1 else if 1 ≤ w.2 then w.1.2 else allAngleCore hΩ w.1 w.2

private theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    z.arg = arctan (z.im / z.re) := by
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr (by intro h; simp [h] at hz)
  have hsq : z.im ^ 2 < ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_pos_of_pos hz]
  have habs : |z.im| < ‖z‖ := by
    have := Real.sqrt_lt_sqrt (sq_nonneg z.im) hsq
    simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnorm.le] using this
  have hlt1 : z.im / ‖z‖ < 1 := (div_lt_one hnorm).mpr ((le_abs_self _).trans_lt habs)
  have hgt1 : -1 < z.im / ‖z‖ := by
    rw [lt_div_iff₀ hnorm]; linarith [(neg_abs_le z.im), habs]
  have harg : z.arg = arcsin (z.im / ‖z‖) := by
    rw [Complex.arg, ite_eq_left hz.le]
  have hmem : z.arg ∈ Ioo (-(π / 2)) (π / 2) := by
    rw [harg]
    exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hgt1, Real.arcsin_lt_pi_div_two.mpr hlt1⟩
  rw [← Complex.tan_arg z, arctan_tan hmem.1 hmem.2]

private theorem dist_sq_scale_unit {X : Type*} [MetricSpace X] (x y : X) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (scale r (unitLift x)) (scale s (unitLift y)) ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * cos (min (dist x y) π) := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [radius_scale hs]
  rcases hs.eq_or_lt with rfl | hs
  · simp [radius_scale hr.le]
  rw [unitLift, unitLift, scale_positive hr, scale_positive hs, dist_sq]
  change (r * 1) ^ 2 + (s * 1) ^ 2 - 2 * (r * 1) * (s * 1) * cos (min (dist x y) π) = _
  simp only [mul_one]

private theorem dist_scale_unit_far {X : Type*} [MetricSpace X] {x y : X} (hxy : π ≤ dist x y)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (scale r (unitLift x)) (scale s (unitLift y)) = r + s := by
  apply eq_of_sq_eq_sq dist_nonneg (add_nonneg hr hs)
  rw [dist_sq_scale_unit x y hr hs, min_eq_right hxy, cos_pi]
  ring

private theorem dist_scale_unit_polar {X : Type*} [MetricSpace X] {x y : X} {r s α β : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hxy : min (dist x y) π = |α - β|) :
    dist (scale r (unitLift x)) (scale s (unitLift y)) = dist (polar α r) (polar β s) := by
  apply eq_of_sq_eq_sq dist_nonneg dist_nonneg
  rw [dist_sq_scale_unit x y hr hs, dist_polar_sq, hxy, cos_abs]

private theorem centeredChord_arg_mem {r₀ r₁ θ t : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hθ₀ : 0 < θ) (hθπ : θ < π) (ht : t ∈ Icc (0 : ℝ) 1) :
    (centeredChord r₀ r₁ θ t).arg ∈ Icc (-(θ / 2)) (θ / 2) := by
  have hre : 0 < (centeredChord r₀ r₁ θ t).re := centeredChord_re_pos hr₀ hr₁ hθ₀.le hθπ ht
  rw [arg_eq_arctan_of_re_pos hre, centeredChord_im, centeredChord_re]
  have hcos : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith⟩
  have hsin : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (half_pos hθ₀) (by linarith [pi_pos])
  have hden : 0 < (1 - t) * r₀ + t * r₁ := by
    rcases ht.1.eq_or_lt with rfl | hp
    · simp [hr₀]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hr₀.le) (mul_pos hp hr₁)
  have htan : 0 < tan (θ / 2) := by rw [tan_eq_sin_div_cos]; exact div_pos hsin hcos
  have hratio : ((t * r₁ - (1 - t) * r₀) * sin (θ / 2)) / (((1 - t) * r₀ + t * r₁) * cos (θ / 2)) =
      ((t * r₁ - (1 - t) * r₀) / ((1 - t) * r₀ + t * r₁)) * tan (θ / 2) := by
    rw [tan_eq_sin_div_cos]; field_simp [hden.ne', hcos.ne']
  rw [hratio]
  have hlo : -1 ≤ (t * r₁ - (1 - t) * r₀) / ((1 - t) * r₀ + t * r₁) := by
    rw [le_div_iff₀ hden]; nlinarith [ht.1, hr₁]
  have hhi : (t * r₁ - (1 - t) * r₀) / ((1 - t) * r₀ + t * r₁) ≤ 1 := by
    rw [div_le_iff₀ hden]; nlinarith [ht.2, hr₀]
  have htan_lo : -(tan (θ / 2)) ≤ ((t * r₁ - (1 - t) * r₀) / ((1 - t) * r₀ + t * r₁)) * tan (θ / 2) := by
    nlinarith
  have htan_hi : ((t * r₁ - (1 - t) * r₀) / ((1 - t) * r₀ + t * r₁)) * tan (θ / 2) ≤ tan (θ / 2) := by
    nlinarith
  have hIoo : θ / 2 ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [pi_pos], by linarith⟩
  have hIoo' : -(θ / 2) ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith, by linarith [pi_pos]⟩
  constructor
  · calc -(θ / 2) = arctan (tan (-(θ / 2))) := (arctan_tan hIoo'.1 hIoo'.2).symm
      _ = arctan (-(tan (θ / 2))) := by rw [tan_neg]
      _ ≤ _ := arctan_mono htan_lo
  · calc _ ≤ arctan (tan (θ / 2)) := arctan_mono htan_hi
      _ = θ / 2 := arctan_tan hIoo.1 hIoo.2

/-- Below the cutoff, the centered chord stays in the right half-plane, so its
ordinary argument is continuous on the closed time interval. -/
theorem continuousOn_centeredChord_arg {r₀ r₁ θ : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁)
    (hθ : 0 ≤ θ) (hπ : θ < π) :
    ContinuousOn (fun t ↦ (centeredChord r₀ r₁ θ t).arg) (Icc 0 1) := by
  have hw : Continuous (centeredChord r₀ r₁ θ) := by unfold centeredChord seg; fun_prop
  intro t ht
  exact ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.mpr
    (.inl (centeredChord_re_pos h₀ h₁ hθ hπ ht)))).comp hw.continuousAt).continuousWithinAt

/-- The base of the positive polar chord stays on the affine segment between its
endpoints, including both endpoint times. -/
theorem allAngleRayEval_base_mem_segment {Ω : Set E} (hΩ : Convex ℝ Ω) (o x y : Ω)
    {r₀ r₁ t : ℝ} (h₀ : 0 < r₀) (h₁ : 0 < r₁) (hθ : 0 < dist x y)
    (hπ : dist x y < π) (ht : t ∈ Icc 0 1) :
    ((baseWithDefault o (allAngleRayEval hΩ x y r₀ r₁ t) : Ω) : E) ∈ segment ℝ (x : E) (y : E) := by
  have hre := centeredChord_re_pos h₀ h₁ hθ.le hπ ht
  have hnorm : 0 < ‖centeredChord r₀ r₁ (dist x y) t‖ := norm_pos_iff.mpr (by
    intro he
    simp [he] at hre)
  simp only [allAngleRayEval, hθ.ne', hπ, ↓reduceIte, unitLift, scale_positive hnorm]
  let α := ((centeredChord r₀ r₁ (dist x y) t).arg + dist x y / 2) / dist x y
  let q := max 0 (min 1 α)
  exact ⟨1 - q, q, sub_nonneg.mpr (max_le zero_le_one (min_le_left _ _)), le_max_left _ _,
    sub_add_cancel 1 q, rfl⟩

/-- The ray formulas preserve constant speed across the switch of rays at the apex. -/
theorem isGeodesicBetween_allAngleRayEval {Ω : Set E} (hΩ : Convex ℝ Ω) (x y : Ω)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) :
    IsGeodesicBetween (allAngleRayEval hΩ x y r₀ r₁)
      (scale r₀ (unitLift x)) (scale r₁ (unitLift y)) := by
  by_cases hθ0 : dist x y = 0
  · have hxy : x = y := dist_eq_zero.mp hθ0
    subst y
    have hfun : allAngleRayEval hΩ x x r₀ r₁ = fun t ↦ scale ((1 - t) * r₀ + t * r₁) (unitLift x) := by
      funext t; simp [allAngleRayEval]
    rw [hfun]
    refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp, by simp⟩
    have hs' : 0 ≤ (1 - s) * r₀ + s * r₁ := add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hr₀.le) (mul_nonneg hs.1 hr₁.le)
    have ht' : 0 ≤ (1 - t) * r₀ + t * r₁ := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hr₀.le) (mul_nonneg ht.1 hr₁.le)
    simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add]
    rw [dist_scale_same_point hs' ht', dist_scale_same_point hr₀.le hr₁.le, radius_unitLift, mul_one, mul_one]
    have e : (1 - s) * r₀ + s * r₁ - ((1 - t) * r₀ + t * r₁) = (t - s) * (r₀ - r₁) := by ring
    rw [e, abs_mul]
  · by_cases hθπ : dist x y < π
    · have hθpos : 0 < dist x y := lt_of_le_of_ne dist_nonneg (Ne.symm hθ0)
      let w : ℝ → ℂ := fun t ↦ centeredChord r₀ r₁ (dist x y) t
      let α : ℝ → ℝ := fun t ↦ ((w t).arg + dist x y / 2) / dist x y
      have hα_mem : ∀ t ∈ Icc (0 : ℝ) 1, α t ∈ Icc (0 : ℝ) 1 := by
        intro t ht
        have hm := centeredChord_arg_mem hr₀ hr₁ hθpos hθπ ht
        exact ⟨div_nonneg (by linarith [hm.1]) hθpos.le, (div_le_one hθpos).mpr (by linarith [hm.2])⟩
      have hseg := isGeodesicBetween_clippedConvexSegment hΩ x y
      have hdist : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          dist (allAngleRayEval hΩ x y r₀ r₁ s) (allAngleRayEval hΩ x y r₀ r₁ t) = dist (w s) (w t) := by
        intro s hs t ht
        have harg_s := centeredChord_arg_mem hr₀ hr₁ hθpos hθπ hs
        have harg_t := centeredChord_arg_mem hr₀ hr₁ hθpos hθπ ht
        have hb : dist (clippedConvexSegment hΩ ((x, y), α s)) (clippedConvexSegment hΩ ((x, y), α t)) =
            |(w s).arg - (w t).arg| := by
          have hd := hseg.1.dist_eq (α s) (hα_mem s hs) (α t) (hα_mem t ht)
          have h0 : clippedConvexSegment hΩ ((x, y), 0) = x := hseg.2.1
          have h1 : clippedConvexSegment hΩ ((x, y), 1) = y := hseg.2.2
          rw [h0, h1] at hd
          rw [hd]
          have e : α t - α s = ((w t).arg - (w s).arg) / dist x y := by dsimp [α]; ring
          rw [e, abs_div, abs_of_pos hθpos, div_mul_cancel₀ _ hθpos.ne', abs_sub_comm]
        have habs : |(w s).arg - (w t).arg| ≤ π := by
          rw [abs_le]; constructor <;> linarith [harg_s.1, harg_s.2, harg_t.1, harg_t.2, hθπ]
        simp only [allAngleRayEval, hθ0, hθπ, ↓reduceIte]
        exact (dist_scale_unit_polar (norm_nonneg (w s)) (norm_nonneg (w t))
          (by rw [hb]; exact min_eq_left habs)).trans
          (congrArg₂ dist (eq_polar_arg_norm (w s)).symm (eq_polar_arg_norm (w t)).symm)
      have harg0 : (polar (-(dist x y / 2)) r₀).arg = -(dist x y / 2) := by
        rw [polar_eq_mul_exp, Complex.arg_real_mul _ hr₀, Complex.arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      have harg1 : (polar (dist x y / 2) r₁).arg = dist x y / 2 := by
        rw [polar_eq_mul_exp, Complex.arg_real_mul _ hr₁, Complex.arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
      refine ⟨⟨fun s hs t ht ↦ ?_⟩, ?_, ?_⟩
      · rw [hdist s hs t ht, hdist 0 zero_mem_unit 1 one_mem_unit]
        exact (isGeodesic_seg (polar (-(dist x y / 2)) r₀) (polar (dist x y / 2) r₁)).dist_eq s hs t ht
      · simp only [allAngleRayEval, hθ0, hθπ, ↓reduceIte, centeredChord, seg_zero,
          norm_polar _ hr₀.le, harg0, neg_add_cancel, zero_div, hseg.2.1]
      · simp only [allAngleRayEval, hθ0, hθπ, ↓reduceIte, centeredChord, seg_one,
          norm_polar _ hr₁.le, harg1, add_halves, div_self hθpos.ne', hseg.2.2]
    · have hpi : π ≤ dist x y := le_of_not_gt hθπ
      have h0_eq : allAngleRayEval hΩ x y r₀ r₁ 0 = scale r₀ (unitLift x) := by
        simp [allAngleRayEval, hθ0, hθπ, hr₀.le]
      have h1_eq : allAngleRayEval hΩ x y r₀ r₁ 1 = scale r₁ (unitLift y) := by
        have hlt : ¬ r₀ + r₁ ≤ r₀ := by linarith
        simp [allAngleRayEval, hθ0, hθπ, hlt]
      refine ⟨⟨fun s hs t ht ↦ ?_⟩, h0_eq, h1_eq⟩
      rw [h0_eq, h1_eq, dist_scale_unit_far hpi hr₀.le hr₁.le]
      simp only [allAngleRayEval, hθ0, hθπ, ↓reduceIte]
      have hsum_pos : 0 < r₀ + r₁ := add_pos hr₀ hr₁
      by_cases hcs : s * (r₀ + r₁) ≤ r₀ <;> by_cases hct : t * (r₀ + r₁) ≤ r₀
      · simp only [hcs, hct, ↓reduceIte]
        rw [dist_scale_same_point (sub_nonneg.mpr hcs) (sub_nonneg.mpr hct), radius_unitLift, mul_one]
        have e : r₀ - s * (r₀ + r₁) - (r₀ - t * (r₀ + r₁)) = (t - s) * (r₀ + r₁) := by ring
        rw [e, abs_mul, abs_of_pos hsum_pos]
      · simp only [hcs, hct, ↓reduceIte]
        have hst : s ≤ t := by nlinarith [le_of_not_ge hct]
        rw [dist_scale_unit_far hpi (sub_nonneg.mpr hcs) (sub_nonneg.mpr (le_of_not_ge hct)),
          abs_of_nonneg (sub_nonneg.mpr hst)]
        ring
      · simp only [hcs, hct, ↓reduceIte]
        have hts : t ≤ s := by nlinarith [le_of_not_ge hcs]
        rw [dist_comm, dist_scale_unit_far hpi (sub_nonneg.mpr hct) (sub_nonneg.mpr (le_of_not_ge hcs)),
          abs_of_nonpos (sub_nonpos.mpr hts)]
        ring
      · simp only [hcs, hct, ↓reduceIte]
        rw [dist_scale_same_point (sub_nonneg.mpr (le_of_not_ge hcs)) (sub_nonneg.mpr (le_of_not_ge hct)),
          radius_unitLift, mul_one]
        have e : s * (r₀ + r₁) - r₀ - (t * (r₀ + r₁) - r₀) = (s - t) * (r₀ + r₁) := by ring
        rw [e, abs_mul, abs_of_pos hsum_pos, abs_sub_comm]

/-- The selection joins every pair of physical cone endpoints, including the empty-base case. -/
theorem isGeodesicBetween_allAngleInterp {Ω : Set E} (hΩ : Convex ℝ Ω)
    (z₀ z₁ : PhysicalCone Ω) :
    IsGeodesicBetween (fun t ↦ allAngleInterp hΩ ((z₀, z₁), t)) z₀ z₁ := by
  have hcore : IsGeodesicBetween (allAngleCore hΩ (z₀, z₁)) z₀ z₁ := by
    classical
    by_cases h₀ : z₀ = apex
    · subst h₀
      refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp [allAngleCore], by simp [allAngleCore]⟩
      simp only [allAngleCore, ↓reduceIte, scale_zero, scale_one, dist_apex_left,
        dist_scale_same_point hs.1 ht.1, abs_sub_comm s t]
    · by_cases h₁ : z₁ = apex
      · subst h₁
        refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp [allAngleCore, h₀], by simp [allAngleCore, h₀]⟩
        simp only [allAngleCore, h₀, ↓reduceIte, sub_zero, sub_self, scale_zero, scale_one,
          dist_apex_right, dist_scale_same_point (sub_nonneg.mpr hs.2) (sub_nonneg.mpr ht.2)]
        rw [show 1 - s - (1 - t) = t - s by ring]
      · rcases z₀ with ⟨u | a⟩
        · cases u; exact (h₀ rfl).elim
        rcases z₁ with ⟨v | b⟩
        · cases v; exact (h₁ rfl).elim
        have hne : Nonempty Ω := ⟨a.1⟩
        have hray := isGeodesicBetween_allAngleRayEval hΩ a.1 b.1 a.2.2 b.2.2
        have hpa : scale (a.2 : ℝ) (unitLift a.1) = positive a := by
          rw [unitLift, scale_positive a.2.2]
          exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))
        have hpb : scale (b.2 : ℝ) (unitLift b.1) = positive b := by
          rw [unitLift, scale_positive b.2.2]
          exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))
        rw [hpa, hpb] at hray
        have hfun : allAngleCore hΩ (positive a, positive b) = allAngleRayEval hΩ a.1 b.1 a.2 b.2 := by
          funext t
          have ea : positive a ≠ apex := h₀
          have eb : positive b ≠ apex := h₁
          simp only [allAngleCore, ea, eb, ↓reduceIte, hne, ↓reduceDIte]
          rfl
        change IsGeodesicBetween (allAngleCore hΩ (positive a, positive b)) (positive a) (positive b)
        rwa [hfun]
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, allAngleInterp hΩ ((z₀, z₁), t) = allAngleCore hΩ (z₀, z₁) t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp only [allAngleInterp, le_refl, ↓reduceIte]; exact hcore.2.1.symm
    rcases ht.2.eq_or_lt with rfl | ht1
    · simp only [allAngleInterp, not_le_of_gt zero_lt_one, le_refl, ↓reduceIte]; exact hcore.2.2.symm
    · simp [allAngleInterp, ht0.not_ge, ht1.not_ge]
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, by simp [allAngleInterp], by simp [allAngleInterp]⟩
  rw [heq s hs, heq t ht, heq 0 zero_mem_unit, heq 1 one_mem_unit]
  exact hcore.1.dist_eq s hs t ht

/-- Joint Borel measurability in both endpoints and the time parameter. -/
theorem measurable_allAngleInterp [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ω : Set E} (hΩ : Convex ℝ Ω) : Measurable (allAngleInterp hΩ) := by
  classical
  have hp : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ w.1.1) := measurable_fst.comp measurable_fst
  have hq : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ w.1.2) := measurable_snd.comp measurable_fst
  have ht : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ w.2) := measurable_snd
  apply Measurable.ite (measurableSet_le ht measurable_const) hp
  apply Measurable.ite (measurableSet_le measurable_const ht) hq
  unfold allAngleCore
  apply Measurable.ite (measurableSet_eq_fun hp measurable_const) (measurable_scale.comp (ht.prodMk hq))
  apply Measurable.ite (measurableSet_eq_fun hq measurable_const)
    (measurable_scale.comp ((measurable_const.sub ht).prodMk hp))
  by_cases hne : Nonempty Ω
  · simp only [hne, ↓reduceDIte, allAngleRayEval]
    have hx : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ baseWithDefault (Classical.choice hne) w.1.1) :=
      (LogEntropyTransport.measurable_baseWithDefault _).comp hp
    have hy : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ baseWithDefault (Classical.choice hne) w.1.2) :=
      (LogEntropyTransport.measurable_baseWithDefault _).comp hq
    have hr₀ : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ radius w.1.1) := measurable_radius.comp hp
    have hr₁ : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ radius w.1.2) := measurable_radius.comp hq
    have hd : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ dist (baseWithDefault (Classical.choice hne) w.1.1)
        (baseWithDefault (Classical.choice hne) w.1.2)) := measurable_dist.comp (hx.prodMk hy)
    have hw : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ centeredChord (radius w.1.1) (radius w.1.2)
        (dist (baseWithDefault (Classical.choice hne) w.1.1)
          (baseWithDefault (Classical.choice hne) w.1.2)) w.2) := by
      simp only [centeredChord, seg, polar_eq_mul_exp]
      fun_prop
    apply Measurable.ite (measurableSet_eq_fun hd measurable_const)
    · exact measurable_scale.comp ((((measurable_const.sub ht).mul hr₀).add (ht.mul hr₁)).prodMk
        (measurable_unitLift.comp hx))
    apply Measurable.ite (measurableSet_lt hd measurable_const)
    · have hα : Measurable (fun w : (PhysicalCone Ω × PhysicalCone Ω) × ℝ ↦ ((centeredChord (radius w.1.1) (radius w.1.2)
          (dist (baseWithDefault (Classical.choice hne) w.1.1)
            (baseWithDefault (Classical.choice hne) w.1.2)) w.2).arg +
          dist (baseWithDefault (Classical.choice hne) w.1.1)
            (baseWithDefault (Classical.choice hne) w.1.2) / 2) /
          dist (baseWithDefault (Classical.choice hne) w.1.1)
            (baseWithDefault (Classical.choice hne) w.1.2)) :=
        ((Complex.measurable_arg.comp hw).add (hd.div_const 2)).div hd
      exact measurable_scale.comp (hw.norm.prodMk (measurable_unitLift.comp
        ((continuous_clippedConvexSegment hΩ).measurable.comp ((hx.prodMk hy).prodMk hα))))
    · apply Measurable.ite (measurableSet_le (ht.mul (hr₀.add hr₁)) hr₀)
      · exact measurable_scale.comp ((hr₀.sub (ht.mul (hr₀.add hr₁))).prodMk (measurable_unitLift.comp hx))
      · exact measurable_scale.comp (((ht.mul (hr₀.add hr₁)).sub hr₀).prodMk (measurable_unitLift.comp hy))
  · simp [hne]

end

end EVIPaper.PhysicalCone
