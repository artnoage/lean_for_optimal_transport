module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Found.G.PhysicalBallCone

/-!
The midpoint radius and base point of a short physical cone chord over a real
inner product space, including equal base points (Appendix B, Lemma `nc:cone-mid`).

Proofs by antigravity. Canonical integration and verification by codex.
-/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Filter Topology Real Sec2

/-- Exact cone-midpoint uniqueness for two positive cone points with `dist x₀ x₁ < π / 2`
in a real inner product space, by the parallelogram identity. -/
theorem cone_midpoint_unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x₀ x₁ : E} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hd : dist x₀ x₁ < Real.pi / 2)
    {pm : PhysicalCone E}
    (hmid : 2 * (PhysicalCone.coneDist (PhysicalCone.positive (x₀, ⟨r₀, hr₀⟩)) pm ^ 2 +
        PhysicalCone.coneDist pm (PhysicalCone.positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) =
      PhysicalCone.coneDist (PhysicalCone.positive (x₀, ⟨r₀, hr₀⟩))
        (PhysicalCone.positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) :
    let θ := dist x₀ x₁
    let θ₁ := arctan (r₀ * sin θ / (r₀ * cos θ + r₁))
    ∃ (xm : E) (rm : ℝ) (hrm : 0 < rm),
      pm = PhysicalCone.positive (xm, ⟨rm, hrm⟩) ∧
      rm ^ 2 = (r₀ ^ 2 + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ) / 4 ∧
      dist xm x₁ = θ₁ ∧
      dist x₀ xm + dist xm x₁ = θ ∧
      (θ = 0 → xm = x₁) ∧
      (0 < θ → xm = (1 - θ₁ / θ) • x₁ + (θ₁ / θ) • x₀) := by
  intro θ θ₁
  let v_m := (Sec3.polar θ r₀ + Sec3.polar 0 r₁) / 2
  let p₀ := PhysicalCone.positive (x₀, ⟨r₀, hr₀⟩)
  let p₁ := PhysicalCone.positive (x₁, ⟨r₁, hr₁⟩)
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ < Real.pi := hd.trans (by linarith [Real.pi_pos])
  have hcos_pos : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hd⟩
  have hsin_nonneg : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi.le
  have hd0m_nn : 0 ≤ PhysicalCone.coneDist p₀ pm := PhysicalCone.coneDist_nonneg _ _
  have hdm1_nn : 0 ≤ PhysicalCone.coneDist pm p₁ := PhysicalCone.coneDist_nonneg _ _
  have hd01_nn : 0 ≤ PhysicalCone.coneDist p₀ p₁ := PhysicalCone.coneDist_nonneg _ _
  have htri := PhysicalCone.coneDist_triangle p₀ pm p₁
  have hsq_eq : (PhysicalCone.coneDist p₀ pm - PhysicalCone.coneDist pm p₁) ^ 2 +
      ((PhysicalCone.coneDist p₀ pm + PhysicalCone.coneDist pm p₁) ^ 2 -
        PhysicalCone.coneDist p₀ p₁ ^ 2) = 0 := by linarith
  have hsum_ge : PhysicalCone.coneDist p₀ p₁ ^ 2 ≤
      (PhysicalCone.coneDist p₀ pm + PhysicalCone.coneDist pm p₁) ^ 2 := by nlinarith
  have hd_eq : PhysicalCone.coneDist p₀ pm = PhysicalCone.coneDist p₀ p₁ / 2 ∧
      PhysicalCone.coneDist pm p₁ = PhysicalCone.coneDist p₀ p₁ / 2 := by
    have hdiff0 : PhysicalCone.coneDist p₀ pm - PhysicalCone.coneDist pm p₁ = 0 := by nlinarith
    have hsum_sq : (PhysicalCone.coneDist p₀ pm + PhysicalCone.coneDist pm p₁) ^ 2 =
        PhysicalCone.coneDist p₀ p₁ ^ 2 := by nlinarith
    have hsum_eq : PhysicalCone.coneDist p₀ pm + PhysicalCone.coneDist pm p₁ =
        PhysicalCone.coneDist p₀ p₁ := by nlinarith
    exact ⟨by linarith, by linarith⟩
  -- Positive endpoint radii and acute separation rule out the apex.
  have hpm_ne_apex : pm ≠ PhysicalCone.apex := by
    intro hap
    rw [hap, PhysicalCone.coneDist_apex_right, PhysicalCone.coneDist_apex_left] at hmid
    have h01 : PhysicalCone.coneDist p₀ p₁ ^ 2 = r₀ ^ 2 + r₁ ^ 2 - 2 * r₀ * r₁ * cos θ := by
      rw [PhysicalCone.coneDist_eq_angularDist x₀, PhysicalCone.angularDist_sq]
      simp [p₀, p₁, PhysicalCone.radius, PhysicalCone.baseWithDefault, PhysicalCone.positive,
        min_eq_left hθpi.le, θ]
    rw [h01] at hmid
    simp only [PhysicalCone.radius, PhysicalCone.positive, Sum.elim_inr] at hmid
    have hpos : 0 < r₀ ^ 2 + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ := by positivity
    linarith
  rcases pm with ⟨⟨⟩ | ⟨xm, ⟨rm, hrm⟩⟩⟩
  · exact (hpm_ne_apex rfl).elim
  let pm' : PhysicalCone E := PhysicalCone.positive (xm, ⟨rm, hrm⟩)
  change PhysicalCone.coneDist p₀ pm' = PhysicalCone.coneDist p₀ p₁ / 2 ∧
    PhysicalCone.coneDist pm' p₁ = PhysicalCone.coneDist p₀ p₁ / 2 at hd_eq
  let α₀ := min (dist x₀ xm) Real.pi
  let α₁ := min (dist xm x₁) Real.pi
  have hα₀ : α₀ ∈ Icc 0 Real.pi := ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
  have hα₁ : α₁ ∈ Icc 0 Real.pi := ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
  have h01_ang : PhysicalCone.coneDist p₀ p₁ = PhysicalCone.angularDist r₀ r₁ θ := by
    rw [PhysicalCone.coneDist_eq_angularDist x₀]
    simp [p₀, p₁, PhysicalCone.radius, PhysicalCone.baseWithDefault, PhysicalCone.positive,
      min_eq_left hθpi.le, θ]
  have h0m_ang : PhysicalCone.coneDist p₀ pm' = PhysicalCone.angularDist r₀ rm α₀ := by
    rw [PhysicalCone.coneDist_eq_angularDist x₀]
    simp [p₀, pm', PhysicalCone.radius, PhysicalCone.baseWithDefault, PhysicalCone.positive, α₀]
  have hm1_ang : PhysicalCone.coneDist pm' p₁ = PhysicalCone.angularDist rm r₁ α₁ := by
    rw [PhysicalCone.coneDist_eq_angularDist x₀]
    simp [p₁, pm', PhysicalCone.radius, PhysicalCone.baseWithDefault, PhysicalCone.positive, α₁]
  -- Embed in `ℂ`: `v₀ = polar θ r₀`, `v₁ = polar 0 r₁`, `wm = polar α₁ rm`.
  let v₀ := Sec3.polar θ r₀
  let v₁ := Sec3.polar 0 r₁
  let wm := Sec3.polar α₁ rm
  have hwm1 : dist wm v₁ = PhysicalCone.angularDist rm r₁ α₁ := rfl
  have hdiff_le : |θ - α₁| ≤ α₀ := by
    have ht1 : θ ≤ α₀ + α₁ := by
      have := PhysicalCone.truncated_angle_triangle x₀ xm x₁
      rwa [min_eq_left hθpi.le] at this
    have ht2 : α₁ ≤ θ + α₀ := by
      have := PhysicalCone.truncated_angle_triangle xm x₀ x₁
      rw [dist_comm xm x₀, min_eq_left hθpi.le] at this
      dsimp [α₁, α₀] at *; linarith
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hwm0_eq : dist wm v₀ = PhysicalCone.angularDist r₀ rm |θ - α₁| := by
    apply eq_of_sq_eq_sq dist_nonneg (PhysicalCone.angularDist_nonneg _ _ _)
    rw [Sec3.dist_polar_sq, PhysicalCone.angularDist_sq]
    have hcos_abs : cos (α₁ - θ) = cos |θ - α₁| := by
      rw [← cos_abs (α₁ - θ), abs_sub_comm]
    rw [hcos_abs]; ring
  have hwm0_le : dist wm v₀ ≤ PhysicalCone.angularDist r₀ rm α₀ := by
    rw [hwm0_eq]
    exact PhysicalCone.angularDist_mono hr₀.le hrm.le (abs_nonneg _) hα₀.2 hdiff_le
  -- The parallelogram identity identifies the planar midpoint.
  have hpara : ‖wm - v_m‖ ^ 2 =
      (1 / 2 : ℝ) * dist wm v₀ ^ 2 + (1 / 2 : ℝ) * dist wm v₁ ^ 2 - (1 / 4 : ℝ) * dist v₀ v₁ ^ 2 := by
    simp only [dist_eq_norm, v_m]
    have h1 : wm - (v₀ + v₁) / 2 = ((wm - v₀) + (wm - v₁)) / 2 := by ring
    have h2 : v₀ - v₁ = (wm - v₁) - (wm - v₀) := by ring
    have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [h1, h2, norm_div, h2n, div_pow]
    have hadd := norm_add_sq_real (wm - v₀) (wm - v₁)
    have hsub := norm_sub_sq_real (wm - v₀) (wm - v₁)
    have hcomm : ‖(wm - v₁) - (wm - v₀)‖ = ‖(wm - v₀) - (wm - v₁)‖ := norm_sub_rev _ _
    rw [hcomm]
    linarith only [hadd, hsub]
  have hv01 : dist v₀ v₁ = PhysicalCone.coneDist p₀ p₁ := h01_ang.symm
  have hwm1_val : dist wm v₁ = PhysicalCone.coneDist p₀ p₁ / 2 := by
    rw [hwm1, ← hm1_ang, hd_eq.2]
  have hwm0_val_le : dist wm v₀ ≤ PhysicalCone.coneDist p₀ p₁ / 2 :=
    hwm0_le.trans_eq (h0m_ang.symm.trans hd_eq.1)
  have hwm_eq_vm : wm = v_m := by
    have hle0 : ‖wm - v_m‖ ^ 2 ≤ 0 := by
      rw [hpara, hv01, hwm1_val]
      nlinarith only [hwm0_val_le, dist_nonneg (x := wm) (y := v₀)]
    have h0 : ‖wm - v_m‖ = 0 := by nlinarith only [hle0, norm_nonneg (wm - v_m)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hwm0_eq_half : dist wm v₀ = PhysicalCone.coneDist p₀ p₁ / 2 := by
    have h0 : ‖wm - v_m‖ ^ 2 = 0 := by rw [hwm_eq_vm, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hpara, hv01, hwm1_val] at h0
    have hsq : dist wm v₀ ^ 2 = (PhysicalCone.coneDist p₀ p₁ / 2) ^ 2 := by linarith only [h0]
    exact eq_of_sq_eq_sq dist_nonneg (by positivity) hsq
  -- Read off the real and imaginary coordinates.
  have hre : rm * cos α₁ = (r₀ * cos θ + r₁) / 2 := by
    have h := congrArg Complex.re hwm_eq_vm
    dsimp only [wm, v_m, v₀, v₁, Sec3.polar] at h
    simp only [Complex.div_ofNat_re, Complex.add_re, cos_zero, mul_one] at h
    exact h
  have him : rm * sin α₁ = r₀ * sin θ / 2 := by
    have h := congrArg Complex.im hwm_eq_vm
    dsimp only [wm, v_m, v₀, v₁, Sec3.polar] at h
    simp only [Complex.div_ofNat_im, Complex.add_im, sin_zero, mul_zero, add_zero] at h
    exact h
  have hrm_sq : rm ^ 2 = (r₀ ^ 2 + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ) / 4 := by
    have hsc := Real.sin_sq_add_cos_sq α₁
    have hscθ := Real.sin_sq_add_cos_sq θ
    calc rm ^ 2 = (rm * sin α₁) ^ 2 + (rm * cos α₁) ^ 2 := by nlinarith only [hsc]
      _ = (r₀ * sin θ / 2) ^ 2 + ((r₀ * cos θ + r₁) / 2) ^ 2 := by rw [him, hre]
      _ = (r₀ ^ 2 * (sin θ ^ 2 + cos θ ^ 2) + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ) / 4 := by ring
      _ = (r₀ ^ 2 + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ) / 4 := by rw [hscθ]; ring
  have hrm_pos : 0 < rm := hrm
  have hcos_α₁_pos : 0 < cos α₁ := by
    have hpos : 0 < (r₀ * cos θ + r₁) / 2 := by positivity
    nlinarith only [hre, hpos, hrm_pos]
  have hα₁_lt_half : α₁ < Real.pi / 2 := by
    by_contra hge
    push Not at hge
    have hle0 : cos α₁ ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith only [hα₁.2, Real.pi_pos])
    linarith only [hcos_α₁_pos, hle0]
  have hdist_m1 : dist xm x₁ = α₁ := by
    by_contra hne
    have hge : Real.pi ≤ dist xm x₁ := by
      by_contra hlt; push Not at hlt
      exact hne (min_eq_left hlt.le).symm
    have hpi : α₁ = Real.pi := min_eq_right hge
    linarith only [hpi, hα₁_lt_half, Real.pi_pos]
  have hα₁_eq_θ₁ : α₁ = θ₁ := by
    have htan : tan α₁ = r₀ * sin θ / (r₀ * cos θ + r₁) := by
      rw [tan_eq_sin_div_cos]
      have hden : r₀ * cos θ + r₁ ≠ 0 := by positivity
      field_simp [hcos_α₁_pos.ne', hden]
      apply mul_left_cancel₀ hrm_pos.ne'
      linear_combination (r₀ * cos θ + r₁) * him - (r₀ * sin θ) * hre
    dsimp only [θ₁]
    rw [← htan, arctan_tan (by linarith only [hα₁.1, Real.pi_pos]) hα₁_lt_half]
  -- Strict decrease of the cosine determines the remaining angle.
  have habs_eq_α₀ : |θ - α₁| = α₀ := by
    have hsq : PhysicalCone.angularDist r₀ rm |θ - α₁| ^ 2 = PhysicalCone.angularDist r₀ rm α₀ ^ 2 := by
      rw [← hwm0_eq, hwm0_eq_half, ← hd_eq.1, h0m_ang]
    rw [PhysicalCone.angularDist_sq, PhysicalCone.angularDist_sq] at hsq
    have hcos_eq : cos |θ - α₁| = cos α₀ := by nlinarith only [hsq, mul_pos hr₀ hrm_pos]
    by_contra hne
    have hlt : |θ - α₁| < α₀ := lt_of_le_of_ne hdiff_le hne
    have hstrict := Real.strictAntiOn_cos ⟨abs_nonneg _, hdiff_le.trans hα₀.2⟩ hα₀ hlt
    linarith only [hcos_eq, hstrict]
  -- Moreover `α₁ ≤ θ` since `sin(θ - α₁) ≥ 0` and `cos(θ - α₁) > 0`.
  have hα₁_le_θ : α₁ ≤ θ := by
    have hsin_sub : rm * sin (θ - α₁) = r₁ * sin θ / 2 := by
      rw [sin_sub]; linear_combination sin θ * hre - cos θ * him
    have hsin_nn : 0 ≤ sin (θ - α₁) := by nlinarith only [hsin_sub, hrm_pos, mul_nonneg hr₁.le hsin_nonneg]
    by_contra hgt
    push Not at hgt
    have hneg : θ - α₁ ∈ Ioo (-Real.pi) 0 := ⟨by linarith only [hθ0, hα₁_lt_half, Real.pi_pos], by linarith only [hgt]⟩
    have hsin_neg : sin (θ - α₁) < 0 := by
      have := sin_pos_of_pos_of_lt_pi (show 0 < -(θ - α₁) by linarith only [hgt]) (by linarith only [hneg.1])
      rw [sin_neg] at this; linarith only [this]
    linarith only [hsin_nn, hsin_neg]
  have hα₀_eq : α₀ = θ - α₁ := by
    rw [← habs_eq_α₀, abs_of_nonneg (sub_nonneg.mpr hα₁_le_θ)]
  have hdist_0m : dist x₀ xm = θ - α₁ := by
    by_contra hne
    have hge : Real.pi ≤ dist x₀ xm := by
      by_contra hlt; push Not at hlt
      have : α₀ = dist x₀ xm := min_eq_left hlt.le
      exact hne (this.symm.trans hα₀_eq)
    have hpi : α₀ = Real.pi := min_eq_right hge
    linarith only [hpi, hα₀_eq, hθpi, hα₁.1]
  refine ⟨xm, rm, hrm, rfl, hrm_sq, hdist_m1.trans hα₁_eq_θ₁, by linarith only [hdist_0m, hdist_m1], ?_, ?_⟩
  · intro hθ0'
    have h0 : dist xm x₁ = 0 := by linarith only [hdist_m1, hα₁.1, hα₁_le_θ, hθ0']
    exact dist_eq_zero.mp h0
  · intro hθpos
    -- Equality in the triangle inequality determines the base point.
    let lam := θ₁ / θ
    let a := x₀ - xm
    let b := xm - x₁
    have ha_norm : ‖a‖ = (1 - lam) * θ := by
      rw [← dist_eq_norm, hdist_0m, hα₁_eq_θ₁]
      dsimp [lam]; field_simp [hθpos.ne']
    have hb_norm : ‖b‖ = lam * θ := by
      rw [← dist_eq_norm, hdist_m1, hα₁_eq_θ₁]
      dsimp [lam]; field_simp [hθpos.ne']
    have hab_norm : ‖a + b‖ = θ := by
      have : a + b = x₀ - x₁ := by dsimp [a, b]; abel
      rw [this, ← dist_eq_norm]
    have hinner : inner ℝ a b = lam * (1 - lam) * θ ^ 2 := by
      have h := norm_add_sq_real a b
      rw [ha_norm, hb_norm, hab_norm] at h
      nlinarith only [h]
    have hcomb_sq : ‖(1 - lam) • b - lam • a‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right]
      simp only [conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [real_inner_comm a b, ha_norm, hb_norm, hinner]
      ring
    have hcomb0 : (1 - lam) • b - lam • a = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hcomb_sq)
    have hlin : (1 - lam) • (xm - x₁) = lam • (x₀ - xm) := sub_eq_zero.mp hcomb0
    -- Solve for `xm`.
    have hadd : (1 - lam) • xm + lam • xm = (1 - lam) • x₁ + lam • x₀ := by
      rw [smul_sub, smul_sub] at hlin
      calc (1 - lam) • xm + lam • xm
          = ((1 - lam) • xm - (1 - lam) • x₁) + (1 - lam) • x₁ + lam • xm := by abel
        _ = (lam • x₀ - lam • xm) + (1 - lam) • x₁ + lam • xm := by rw [hlin]
        _ = (1 - lam) • x₁ + lam • x₀ := by abel
    rw [← add_smul, sub_add_cancel, one_smul] at hadd
    exact hadd

/-- The same midpoint formula on the cone over any subset of the ambient space.
Both distances on the base are intrinsic subtype distances. (codex) -/
theorem cone_midpoint_unique_subtype {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Set E} {x₀ x₁ : K} {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hd : dist x₀ x₁ < π / 2) {pm : PhysicalCone K}
    (hmid : 2 * (dist (positive (x₀, ⟨r₀, hr₀⟩)) pm ^ 2 +
        dist pm (positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) =
        dist (positive (x₀, ⟨r₀, hr₀⟩)) (positive (x₁, ⟨r₁, hr₁⟩)) ^ 2) :
    let θ := dist x₀ x₁
    let θ₁ := arctan (r₀ * sin θ / (r₀ * cos θ + r₁))
    ∃ (x : K) (r : ℝ) (hr : 0 < r), pm = positive (x, ⟨r, hr⟩) ∧
      r ^ 2 = (r₀ ^ 2 + r₁ ^ 2 + 2 * r₀ * r₁ * cos θ) / 4 ∧
      dist x x₁ = θ₁ ∧ dist x₀ x + dist x x₁ = θ ∧
      (θ = 0 → x = x₁) ∧
      (0 < θ → (x : E) = (1 - θ₁ / θ) • (x₁ : E) + (θ₁ / θ) • (x₀ : E)) := by
  have hi := (isometry_subtypeInclusion K).dist_eq
  let p₀ := positive (x₀, ⟨r₀, hr₀⟩)
  let p₁ := positive (x₁, ⟨r₁, hr₁⟩)
  have he : 2 * (dist (subtypeInclusion p₀) (subtypeInclusion pm) ^ 2 +
      dist (subtypeInclusion pm) (subtypeInclusion p₁) ^ 2) =
      dist (subtypeInclusion p₀) (subtypeInclusion p₁) ^ 2 := by simpa only [hi] using hmid
  obtain ⟨xm, rm, hrm, hc, hr, h1, h01, hz, hp⟩ :=
    cone_midpoint_unique (x₀ := (x₀ : E)) (x₁ := (x₁ : E)) hr₀ hr₁ hd (pm := subtypeInclusion pm) he
  rcases pm with ⟨_ | ⟨x, r⟩⟩
  · cases hc
  · change positive ((x : E), r) = positive (xm, ⟨rm, hrm⟩) at hc
    obtain ⟨rfl, hrad⟩ := Prod.mk.inj (positive_injective hc)
    cases hrad
    exact ⟨x, rm, hrm, rfl, hr, h1, h01, fun h ↦ Subtype.ext (hz h), hp⟩

end EVIPaper.PhysicalCone
