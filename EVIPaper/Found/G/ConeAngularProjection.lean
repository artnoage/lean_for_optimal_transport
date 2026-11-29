module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Transfer

/-! # Projecting a cone chord in angular time

The angular coordinate of a positive planar chord determines every pairwise
base distance along a cone geodesic with the same endpoint data.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2.MetricCone

open Set Real Sec3

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C] (K : MetricCone P C)

/-- Compare two cone points with planar polar points of the same positive radii. -/
private theorem base_dist_of_polar {p q : P} {r s θ η : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hθ : θ ∈ Icc (0 : ℝ) π) (hη : η ∈ Icc (0 : ℝ) π)
    (h : dist (K.scale r p) (K.scale s q) = dist (polar θ r) (polar η s)) :
    dist p q = |θ - η| := by
  have hsq := congrArg (fun d : ℝ ↦ d ^ 2) h
  rw [K.dist_sq _ _ _ _ hr.le hs.le, dist_polar_sq] at hsq
  apply injOn_cos ⟨dist_nonneg, K.dist_le_pi p q⟩
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hθ.1, hη.2], by linarith [hθ.2, hη.1]⟩⟩
  rw [cos_abs]
  apply mul_left_cancel₀ (show 2 * r * s ≠ 0 by positivity)
  linarith only [hsq]

/-- Any parametrization of the planar chord by angle and positive radius projects a
cone geodesic to a base geodesic. The choices at the two endpoints are fixed explicitly. -/
theorem project_chord_by_angle {p q : P} {a b : ℝ} {γ : ℝ → C}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hγ : IsGeodesicBetween γ (K.scale a p) (K.scale b q))
    {u r : ℝ → ℝ} (h0 : u 0 = 0) (h1 : u 1 = 1)
    (hchord : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ Icc 0 1 ∧ 0 < r t ∧
      seg (polar 0 a) (polar (dist p q) b) (u t) = polar (t * dist p q) (r t)) :
    ∃ σ : ℝ → P, IsGeodesicBetween σ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      K.scale (r t) (σ t) = γ (u t) := by
  classical
  let : Nonempty P := ⟨p⟩
  let L := dist p q
  let A := polar 0 a
  let B := polar L b
  have hd : dist (γ 0) (γ 1) = dist A B :=
    hγ.dist_endpoints.trans (dist_scale_eq_dist_polar K p q ha hb)
  have hrad {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : K.radius (γ (u t)) = r t := by
    obtain ⟨hu, hr, hw⟩ := hchord t ht
    apply eq_of_sq_eq_sq (K.radius_nonneg _) hr.le
    calc
      _ = ‖seg A B (u t)‖ ^ 2 := by
        rw [K.radius_sq_of_isGeodesic hγ.1 hu, hd, hγ.2.1, hγ.2.2,
          K.radius_scale _ ha, K.radius_scale _ hb, norm_seg_sq, Complex.dist_eq]
        simp only [A, B, norm_polar _ ha, norm_polar _ hb]
      _ = _ := by rw [hw, norm_polar _ hr.le]
  choose height base hheight hbase using fun t : ℝ ↦ K.exists_rep (γ (u t))
  let σ (t : ℝ) := if t = 0 then p else if t = 1 then q else base t
  have hp : σ 0 = p := by simp [σ]
  have hq : σ 1 = q := by simp [σ]
  have rep {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : K.scale (r t) (σ t) = γ (u t) := by
    rw [← hrad ht]
    by_cases ht0 : t = 0
    · rw [ht0, hp, h0, hγ.2.1, K.radius_scale _ ha]
    by_cases ht1 : t = 1
    · rw [ht1, hq, h1, hγ.2.2, K.radius_scale _ hb]
    simp [σ, ht0, ht1, ← hbase t, K.radius_scale _ (hheight t)]
  refine ⟨σ, ⟨⟨?_⟩, hp, hq⟩, fun _ ht ↦ rep ht⟩
  intro s hs t ht
  obtain ⟨hus, hrs, hws⟩ := hchord s hs
  obtain ⟨hut, hrt, hwt⟩ := hchord t ht
  have angle {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : v * L ∈ Icc (0 : ℝ) π :=
    ⟨mul_nonneg hv.1 dist_nonneg, (mul_le_of_le_one_left dist_nonneg hv.2).trans (K.dist_le_pi p q)⟩
  have hdist : dist (K.scale (r s) (σ s)) (K.scale (r t) (σ t)) =
      dist (polar (s * L) (r s)) (polar (t * L) (r t)) := by
    rw [rep hs, rep ht, ← hws, ← hwt, hγ.1.dist_eq _ hus _ hut,
      (isGeodesic_seg A B).dist_eq _ hus _ hut, seg_zero, seg_one, hd]
  rw [hp, hq, K.base_dist_of_polar hrs hrt (angle hs) (angle ht) hdist,
    ← sub_mul, abs_mul, abs_of_nonneg (show 0 ≤ L from dist_nonneg), abs_sub_comm]

/-- A cone point of positive radius determines its direction in a metric base. -/
theorem scale_injective_of_pos {B D : Type*} [MetricSpace B] [PseudoMetricSpace D]
    (cone : MetricCone B D) {r : ℝ} (hr : 0 < r) : Function.Injective (cone.scale r) := by
  intro p q h
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) π := ⟨le_rfl, pi_pos.le⟩
  apply dist_eq_zero.mp
  have d := cone.base_dist_of_polar (p := p) (q := q) hr hr h0 h0 (by rw [h, dist_self, dist_self])
  simpa using d

end EVIPaper.Sec2.MetricCone
