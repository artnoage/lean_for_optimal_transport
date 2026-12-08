module

public import CurvatureSign.GraphCones.Apex
public import EVIPaper.Found.G.PhysicalConeRadialLaw

/-!
# Radial and transverse coordinates on a cone chord

At a node of positive radius, every ambient geodesic starting there has affine radial
projection and linear unsigned transverse coordinate, including chords entering the apex.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

/-- Angle to a fixed direction, truncated at π; the choice at the apex has zero weight. -/
noncomputable def rayAngle (v : Γ) (p : PhysicalCone Γ) : ℝ :=
  min (dist v (baseWithDefault v p)) π

noncomputable def radialCoord (v : Γ) (p : PhysicalCone Γ) : ℝ := radius p * cos (rayAngle v p)

noncomputable def normalCoord (v : Γ) (p : PhysicalCone Γ) : ℝ := radius p * sin (rayAngle v p)

theorem rayAngle_mem (v : Γ) (p : PhysicalCone Γ) : rayAngle v p ∈ Icc 0 π :=
  ⟨le_min dist_nonneg pi_pos.le, min_le_right _ _⟩

theorem normalCoord_nonneg (v : Γ) (p : PhysicalCone Γ) : 0 ≤ normalCoord v p :=
  mul_nonneg (radius_nonneg _) (sin_nonneg_of_nonneg_of_le_pi (rayAngle_mem v p).1 (rayAngle_mem v p).2)

theorem normalCoord_le (v : Γ) (p : PhysicalCone Γ) : normalCoord v p ≤ radius p := by
  simpa only [normalCoord, mul_one] using
    mul_le_mul_of_nonneg_left (sin_le_one (rayAngle v p)) (radius_nonneg p)

theorem radialCoord_le (v : Γ) (p : PhysicalCone Γ) : radialCoord v p ≤ radius p := by
  simpa only [radialCoord, mul_one] using
    mul_le_mul_of_nonneg_left (cos_le_one (rayAngle v p)) (radius_nonneg p)

theorem frame_sq (v : Γ) (p : PhysicalCone Γ) :
    radialCoord v p ^ 2 + normalCoord v p ^ 2 = radius p ^ 2 := by
  unfold radialCoord normalCoord
  linear_combination radius p ^ 2 * sin_sq_add_cos_sq (rayAngle v p)

theorem continuousAt_base_positive (o : Γ) (q : Γ × Ioi (0 : ℝ)) :
    ContinuousAt (baseWithDefault o) (positive q) :=
  isOpenEmbedding_positive.continuousAt_iff.mp continuousAt_fst

theorem dist_sq_frame (q : Γ × Ioi (0 : ℝ)) (p : PhysicalCone Γ) :
    dist (positive q) p ^ 2 = (q.2 : ℝ) ^ 2 + radius p ^ 2 -
      2 * (q.2 : ℝ) * radialCoord q.1 p := by
  have h := dist_sq_baseWithDefault q.1 (positive q) p
  change _ = (q.2 : ℝ) ^ 2 + radius p ^ 2 -
    2 * (q.2 : ℝ) * radius p * cos (rayAngle q.1 p) at h
  rw [h, radialCoord]
  ring

/-- In the frame of the initial node the radial component varies affinely and the
unsigned transverse component is exactly the corresponding endpoint component times t. -/
theorem frame_on_chord (q : Γ × Ioi (0 : ℝ)) {p : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ (positive q) p) {t : ℝ} (ht : t ∈ Icc 0 1) :
    radialCoord q.1 (γ t) = q.2 + t * (radialCoord q.1 p - q.2) ∧
      normalCoord q.1 (γ t) = t * normalCoord q.1 p := by
  have hr := radius_sq_on_segment hγ.1 ht
  have hd := hγ.1.dist_zero_left ht
  rw [hγ.2.1, hγ.2.2, radius_positive] at hr
  rw [hγ.2.1, hγ.2.2] at hd
  have hf := dist_sq_frame q (γ t)
  rw [hd, mul_pow, dist_sq_frame q p, hr, dist_sq_frame q p] at hf
  have he : radialCoord q.1 (γ t) = q.2 + t * (radialCoord q.1 p - q.2) := by
    have hzero : (q.2 : ℝ) * (radialCoord q.1 (γ t) - (q.2 + t * (radialCoord q.1 p - q.2))) = 0 := by
      linear_combination hf / 2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left q.2.2.ne')
  refine ⟨he, (sq_eq_sq₀ (normalCoord_nonneg _ _) (mul_nonneg ht.1 (normalCoord_nonneg _ _))).mp ?_⟩
  rw [dist_sq_frame q p] at hr
  have h1 := frame_sq q.1 (γ t)
  rw [he, hr] at h1
  linear_combination h1 - t ^ 2 * frame_sq q.1 p

/-- In particular, squared speed is the sum of the squares of the two frame components. -/
theorem speed_sq_frame (q : Γ × Ioi (0 : ℝ)) (p : PhysicalCone Γ) :
    dist (positive q) p ^ 2 =
      (radialCoord q.1 p - q.2) ^ 2 + normalCoord q.1 p ^ 2 := by
  rw [dist_sq_frame]
  linear_combination -frame_sq q.1 p

theorem radialCoord_midpoint (q : Γ × Ioi (0 : ℝ)) {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ)
    {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hm : γ ((a + b) / 2) = positive q) :
    radialCoord q.1 (γ a) + radialCoord q.1 (γ b) = 2 * q.2 := by
  let g := fun t : ℝ ↦ γ (a + t * (b - a))
  have hg : IsGeodesicBetween g (γ a) (γ b) := (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hc : g (1 / 2) = positive q := by
    change γ _ = _
    rwa [show a + 1 / 2 * (b - a) = (a + b) / 2 by ring]
  have hr := radius_sq_on_segment hg.1 hhalf
  have hx := hg.1.dist_zero_left hhalf
  have hy := hg.1.dist_one_right hhalf
  rw [hc, radius_positive, hg.2.1, hg.2.2] at hr
  rw [hc, hg.2.1, hg.2.2, dist_comm (γ a)] at hx
  rw [hc, hg.2.1, hg.2.2] at hy
  have h₀ := dist_sq_frame q (γ a)
  have h₁ := dist_sq_frame q (γ b)
  rw [hx] at h₀
  rw [hy] at h₁
  have hzero : (q.2 : ℝ) * (radialCoord q.1 (γ a) + radialCoord q.1 (γ b) - 2 * q.2) = 0 := by
    linear_combination (h₀ + h₁) / 2 - hr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left q.2.2.ne')

/-- One affine upper bound for the observer cost, with unit coefficient on the inward
component. It also covers a clipped shortest route of length at least π. -/
private theorem neg_cos_le_radial_add_normal {a b d : ℝ}
    (ha : a ∈ Icc 0 (π / 2)) (hb : b ∈ Icc 0 π) (hd : d ∈ Icc 0 π) (htri : d ≤ a + b) :
    -cos d ≤ -cos b * cos a + sin a := by
  have hs := sin_nonneg_of_nonneg_of_le_pi ha.1 (ha.2.trans (by linarith [pi_pos]))
  by_cases hab : a + b ≤ π
  · have hcos := cos_le_cos_of_nonneg_of_le_pi hd.1 hab htri
    rw [cos_add] at hcos
    linarith only [hcos, mul_le_mul_of_nonneg_left (sin_le_one b) hs]
  · have hcos := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π - a by linarith [ha.2, pi_pos])
      hb.2 (show π - a ≤ b by linarith only [hab])
    rw [cos_pi_sub] at hcos
    have hca := cos_nonneg_of_mem_Icc (show a ∈ Icc (-(π / 2)) (π / 2) from
      ⟨by linarith [ha.1, pi_pos], ha.2⟩)
    nlinarith only [neg_one_le_cos d, sin_sq_add_cos_sq a, mul_le_mul_of_nonneg_right hcos hca,
      mul_le_mul_of_nonneg_right (sin_le_one a) hs]

noncomputable def cosineCost (w p : PhysicalCone Γ) := (dist p w ^ 2 - radius p ^ 2 - radius w ^ 2) / 2

theorem cosineCost_at_positive (q : Γ × Ioi (0 : ℝ)) (w : PhysicalCone Γ) :
    cosineCost w (positive q) = -(q.2 : ℝ) * radialCoord q.1 w := by
  rw [cosineCost, dist_sq_frame, radius_positive]
  ring

theorem cosineCost_upper (v : Γ) (w p : PhysicalCone Γ) (ha : rayAngle v p ≤ π / 2) :
    cosineCost w p ≤ -(radialCoord v w) * radialCoord v p + radius w * normalCoord v p := by
  let x := baseWithDefault v p
  let y := baseWithDefault v w
  let d := min (dist x y) π
  have htri := truncated_angle_triangle x v y
  rw [dist_comm x v] at htri
  have hcos := neg_cos_le_radial_add_normal ⟨(rayAngle_mem v p).1, ha⟩ (rayAngle_mem v w)
    (show d ∈ Icc 0 π from ⟨le_min dist_nonneg pi_pos.le, min_le_right _ _⟩) htri
  have hc : cosineCost w p = radius p * radius w * (-cos d) := by
    rw [cosineCost, dist_sq_baseWithDefault v]
    dsimp [d, x, y]
    ring
  rw [hc, radialCoord, radialCoord, normalCoord]
  linarith only [mul_le_mul_of_nonneg_left hcos (mul_nonneg (radius_nonneg p) (radius_nonneg w))]

end CurvatureSign.GraphCone
