module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalChordGeometry
public import EVIPaper.Found.G.PhysicalConeInterpolation

/-! Author: codex. Rigidity of the planar chord representation of a physical
cone geodesic between positive-radius points at base distance less than π. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Set Sec2 Sec3

private theorem polar_dist_sub (r s u v : ℝ) :
    dist (polar u r) (polar v s) = angularDist r s (v - u) := by
  apply eq_of_sq_eq_sq dist_nonneg (angularDist_nonneg _ _ _)
  rw [dist_polar_sq, angularDist_sq, ← Real.cos_neg (v - u), neg_sub]

private theorem angle_eq_of_angularDist_eq {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi)
    (h : angularDist r s a = angularDist r s b) : a = b := by
  apply Real.injOn_cos ha hb
  have he := congrArg (fun x : ℝ ↦ x ^ 2) h
  rw [angularDist_sq, angularDist_sq] at he
  apply mul_left_cancel₀ (show 2 * r * s ≠ 0 by positivity)
  linarith only [he]

private theorem angle_of_truncation {d a : ℝ} (he : min d Real.pi = a) (ha : a < Real.pi) : d = a := by
  by_cases hd : d ≤ Real.pi
  · simpa only [min_eq_left hd] using he
  · rw [min_eq_right (le_of_not_ge hd)] at he
    exact (ha.ne he.symm).elim

private theorem arg_polar_centered {a r : ℝ} (hr : 0 < r) (ha : a ∈ Ioc (-Real.pi) Real.pi) :
    (polar a r).arg = a := by
  rw [polar_eq_mul_exp, Complex.arg_real_mul _ hr, Complex.arg_exp_mul_I]
  rw [toIocMod_eq_self]
  exact ⟨ha.1, by linarith [ha.2]⟩

/-- Positive endpoint radii and an angular separation below π determine the
radius and both base subdistances of every point on an arbitrary cone geodesic. -/
theorem geodesic_centeredChord_distances {X : Type*} [MetricSpace X] (o : X)
    {γ : ℝ → PhysicalCone X} (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < Real.pi)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let x := fun u ↦ baseWithDefault o (γ u)
    let θ := dist (x 0) (x 1)
    let w := centeredChord (radius (γ 0)) (radius (γ 1)) θ t
    0 < w.re ∧ radius (γ t) = ‖w‖ ∧ dist (x 0) (x t) = w.arg + θ / 2 ∧
      dist (x t) (x 1) = θ - (w.arg + θ / 2) := by
  intro x θ w
  let r := fun u ↦ radius (γ u)
  let A := min (dist (x 0) (x t)) Real.pi
  let B := min (dist (x t) (x 1)) Real.pi
  let ψ := min A θ
  have hA : A ∈ Icc 0 Real.pi := ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
  have hB : B ∈ Icc 0 Real.pi := ⟨le_min dist_nonneg Real.pi_pos.le, min_le_right _ _⟩
  have hθ₀ : 0 ≤ θ := dist_nonneg
  have htri : θ ≤ A + B := by
    have h := truncated_angle_triangle (x 0) (x t) (x 1)
    change min θ Real.pi ≤ A + B at h
    rwa [min_eq_left (show θ ≤ Real.pi from hθ.le)] at h
  have hψ₀ : 0 ≤ ψ := le_min hA.1 hθ₀
  have hψθ : ψ ≤ θ := min_le_right _ _
  have hψA : ψ ≤ A := min_le_left _ _
  have hψB : θ - ψ ≤ B := by
    by_cases h : A ≤ θ
    · rw [show ψ = A from min_eq_left h]
      linarith only [htri]
    · rw [show ψ = θ from min_eq_right (le_of_not_ge h), sub_self]
      exact hB.1
  let u := polar (-(θ / 2)) (r 0)
  let v := polar (θ / 2) (r 1)
  let z := polar (ψ - θ / 2) (r t)
  have flat (a b : ℝ) : dist (γ a) (γ b) =
      angularDist (r a) (r b) (min (dist (x a) (x b)) Real.pi) :=
    coneDist_eq_angularDist o (γ a) (γ b)
  have huv : dist u v = dist (γ 0) (γ 1) := by
    rw [flat]
    change dist (polar _ _) (polar _ _) = angularDist _ _ (min θ Real.pi)
    rw [polar_dist_sub, min_eq_left hθ.le, show θ / 2 - -(θ / 2) = θ by ring]
  have huz : dist u z = angularDist (r 0) (r t) ψ := by
    rw [show dist u z = _ from polar_dist_sub (r 0) (r t) (-(θ / 2)) (ψ - θ / 2)]
    congr 1
    ring
  have hzv : dist z v = angularDist (r t) (r 1) (θ - ψ) := by
    rw [show dist z v = _ from polar_dist_sub (r t) (r 1) (ψ - θ / 2) (θ / 2)]
    congr 1
    ring
  have hleft : dist u z ≤ dist (γ 0) (γ t) := by
    rw [huz, flat]
    exact angularDist_mono hr₀.le (radius_nonneg _) hψ₀ hA.2 hψA
  have hright : dist z v ≤ dist (γ t) (γ 1) := by
    rw [hzv, flat]
    exact angularDist_mono (radius_nonneg _) hr₁.le (sub_nonneg.mpr hψθ) hB.2 hψB
  have htotal : dist (γ 0) (γ t) + dist (γ t) (γ 1) = dist u v := by
    rw [hγ.dist_zero_left ht, hγ.dist_one_right ht, huv]
    ring
  have hleftEq : dist u z = dist (γ 0) (γ t) := by
    linarith only [htotal, dist_triangle u z v, hleft, hright]
  have hrightEq : dist z v = dist (γ t) (γ 1) := by
    linarith only [htotal, dist_triangle u z v, hleft, hright]
  have hzw : z = w := by
    have h := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul
      (hleftEq.trans ((hγ.dist_zero_left ht).trans (congrArg (t * ·) huv.symm)))
      (hrightEq.trans ((hγ.dist_one_right ht).trans (congrArg ((1 - t) * ·) huv.symm)))
    change z = (1 - t) • u + t • v
    rwa [AffineMap.lineMap_apply_module] at h
  have hnorm : r t = ‖w‖ := by rw [← hzw, norm_polar _ (radius_nonneg _)]
  have hre : 0 < w.re := centeredChord_re_pos hr₀ hr₁ hθ₀ hθ ht
  have hrt : 0 < r t := by rw [hnorm]; exact hre.trans_le (Complex.re_le_norm _)
  have e₀ : dist (x 0) (x t) = ψ := by
    apply angle_of_truncation _ (hψθ.trans_lt hθ)
    apply angle_eq_of_angularDist_eq hr₀ hrt hA ⟨hψ₀, hψθ.trans hθ.le⟩
    exact ((flat 0 t).symm.trans hleftEq.symm).trans huz
  have e₁ : dist (x t) (x 1) = θ - ψ := by
    apply angle_of_truncation _ ((sub_le_self _ hψ₀).trans_lt hθ)
    apply angle_eq_of_angularDist_eq hrt hr₁ hB ⟨sub_nonneg.mpr hψθ, (sub_le_self _ hψ₀).trans hθ.le⟩
    exact ((flat t 1).symm.trans hrightEq.symm).trans hzv
  have harg : w.arg = ψ - θ / 2 := by
    rw [← hzw]
    exact arg_polar_centered hrt ⟨by linarith [Real.pi_pos], by linarith⟩
  exact ⟨hre, hnorm, by linarith only [e₀, harg], by linarith only [e₁, harg]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]
  {γ : ℝ → PhysicalCone E}

/-- In a strictly convex normed base, the two subdistances identify the base point
as the explicit Euclidean segment interpolation. This also covers coincident bases. -/
theorem geodesic_centeredChord_coordinates (o : E) (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < Real.pi)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    let x₀ := baseWithDefault o (γ 0)
    let x₁ := baseWithDefault o (γ 1)
    let θ := dist x₀ x₁
    let w := centeredChord (radius (γ 0)) (radius (γ 1)) θ t
    0 < w.re ∧ radius (γ t) = ‖w‖ ∧
      baseWithDefault o (γ t) = x₀ + (w.arg + θ / 2) • (θ⁻¹ • (x₁ - x₀)) := by
  intro x₀ x₁ θ w
  obtain ⟨hre, hr, ha, hb⟩ := geodesic_centeredChord_distances o hγ hr₀ hr₁ hθ ht
  let c := w.arg + θ / 2
  let y := baseWithDefault o (γ t)
  change dist x₀ y = c at ha
  change dist y x₁ = θ - c at hb
  refine ⟨hre, hr, ?_⟩
  by_cases hzero : θ = 0
  · have hc := (dist_nonneg (x := y) (y := x₁)).trans_eq hb
    have hxy : x₀ = y := dist_eq_zero.mp (by linarith only [ha, hc, hzero, dist_nonneg (x := x₀) (y := y)])
    simp only [hzero, inv_zero, zero_smul, smul_zero, add_zero]
    exact hxy.symm
  have hm : c / θ * θ = c := div_mul_cancel₀ _ hzero
  have hpart : dist x₀ y = (c / θ) * dist x₀ x₁ := ha.trans hm.symm
  have hrest : dist y x₁ = (1 - c / θ) * dist x₀ x₁ := by
    change _ = (1 - c / θ) * θ
    rw [sub_mul, one_mul, hm, hb]
  have hy := eq_lineMap_of_dist_eq_mul_of_dist_eq_mul hpart hrest
  change y = x₀ + c • (θ⁻¹ • (x₁ - x₀))
  rwa [AffineMap.lineMap_apply_module', div_eq_mul_inv, mul_smul, add_comm] at hy

/-- Every base point on the cone geodesic belongs to the closed Euclidean segment. -/
theorem geodesic_centeredChord_base_mem_segment (o : E) (hγ : IsGeodesic γ)
    (hr₀ : 0 < radius (γ 0)) (hr₁ : 0 < radius (γ 1))
    (hθ : dist (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) < Real.pi)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    baseWithDefault o (γ t) ∈ segment ℝ (baseWithDefault o (γ 0)) (baseWithDefault o (γ 1)) := by
  obtain ⟨_, _, ha, hb⟩ := geodesic_centeredChord_distances o hγ hr₀ hr₁ hθ ht
  apply Wbtw.mem_segment
  rw [← dist_add_dist_eq_iff, ha, hb]
  ring

end EVIPaper.PhysicalCone
