module

public import CurvatureSign.GraphCones.Correction

/-!
# Uniform Lipschitz estimates on graph-cone balls

The angular profile is Lipschitz for the intrinsic graph distance. The truncated
cosine law then bounds the distance between two possibly different radii.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.FiniteMetricLink

open Set Real EVIPaper EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ] (G : FiniteMetricLink Γ)

theorem height_lip_edge (i : G.Edge) (hπ : (G.edge i).length < π)
    {u v : Γ} (hu : u ∈ (G.edge i).points) (hv : v ∈ (G.edge i).points) :
    |G.height u - G.height v| ≤ G.profileBound * dist u v := by
  obtain ⟨θ, hθ, rfl⟩ := hu
  obtain ⟨α, hα, rfl⟩ := hv
  let l := (G.edge i).length
  have hl : 0 < l := (G.edge i).positive
  have hc : 0 < cos (l / 2) := cos_pos_of_mem_Ioo
    ⟨by linarith [pi_pos], by linarith only [hπ]⟩
  rw [G.height_arc _ hπ hθ, G.height_arc _ hπ hα, (G.edge i).arclength _ hθ _ hα]
  change |cos (θ - l / 2) / cos (l / 2) - cos (α - l / 2) / cos (l / 2)| ≤ _
  rw [← sub_div, abs_div, abs_of_pos hc, div_eq_inv_mul]
  have hb := abs_cos_sub_cos_le (θ - l / 2) (α - l / 2)
  rw [sub_sub_sub_cancel_right] at hb
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le)).trans
    (mul_le_mul_of_nonneg_right (G.inv_cos_le_profileBound i) (abs_nonneg _))

private theorem height_to_vertex (hshort : ∀ i, (G.edge i).length < π) (u v : Γ)
    (hsep : ¬∃ i, u ∈ (G.edge i).points ∧ v ∈ (G.edge i).points) :
    |G.height u - 1| ≤ G.profileBound * dist u v := by
  have hK := zero_le_one.trans G.one_le_profileBound
  rcases G.cover u with hu | ⟨i, θ, hθ, rfl⟩
  · rw [G.height_vertex hu, sub_self, abs_zero]
    exact mul_nonneg hK dist_nonneg
  let E := G.edge i
  have ht : θ ∈ Icc 0 E.length := ⟨hθ.1.le, hθ.2.le⟩
  have hi : E.arc θ ∈ E.points := ⟨θ, ht, rfl⟩
  have hv : v ∉ E.points := fun h ↦ hsep ⟨i, hi, h⟩
  have d₀ := G.height_lip_edge i (hshort i) hi
    (show E.arc 0 ∈ E.points from ⟨0, ⟨le_rfl, E.positive.le⟩, rfl⟩)
  have d₁ := G.height_lip_edge i (hshort i) hi
    (show E.arc E.length ∈ E.points from ⟨_, ⟨E.positive.le, le_rfl⟩, rfl⟩)
  rw [G.height_vertex (G.ends i).1, E.arclength _ ht _ ⟨le_rfl, E.positive.le⟩,
    sub_zero, abs_of_nonneg ht.1] at d₀
  rw [G.height_vertex (G.ends i).2, E.arclength _ ht _ ⟨E.positive.le, le_rfl⟩,
    abs_of_nonpos (sub_nonpos.mpr ht.2), neg_sub] at d₁
  rw [G.dist_edge_outside i ht hv, mul_min_of_nonneg _ _ hK]
  exact le_min (d₀.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) hK))
    (d₁.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right dist_nonneg) hK))

theorem height_lip (hshort : ∀ i, (G.edge i).length < π) (u v : Γ) :
    |G.height u - G.height v| ≤ (2 * G.profileBound) * dist u v := by
  by_cases h : ∃ i, u ∈ (G.edge i).points ∧ v ∈ (G.edge i).points
  · obtain ⟨i, hu, hv⟩ := h
    linarith only [G.height_lip_edge i (hshort i) hu hv,
      mul_nonneg (zero_le_one.trans G.one_le_profileBound) (dist_nonneg (x := u) (y := v))]
  · have hx := G.height_to_vertex hshort u v h
    have hy := G.height_to_vertex hshort v u (by
      rintro ⟨i, hv, hu⟩
      exact h ⟨i, hu, hv⟩)
    rw [dist_comm v u, abs_sub_comm (G.height v) 1] at hy
    linarith only [abs_sub_le (G.height u) 1 (G.height v), hx, hy]

/-- In the short-angle regime, the cone distance controls the smaller radius times the
angular separation. This includes coincident directions and an endpoint at the apex. -/
theorem smallRadius_mul_angle_le {u v : Γ} {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hπ : dist u v ≤ π) :
    r * dist u v ≤ (π / 2) * dist (rayPoint u r) (rayPoint v s) := by
  let d := dist u v
  let D := dist (rayPoint u r) (rayPoint v s)
  have hd : 0 ≤ d := dist_nonneg
  have hD : 0 ≤ D := dist_nonneg
  have hsq := dist_sq_rayPoint u v hr (hr.trans hrs)
  rw [min_eq_right hπ] at hsq
  change D ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * cos d at hsq
  have trig : 1 - cos d = 2 * sin (d / 2) ^ 2 := by
    rw [show d = 2 * (d / 2) by ring] at ⊢
    rw [cos_two_mul, show 2 * (d / 2) / 2 = d / 2 by ring]
    linarith only [sin_sq_add_cos_sq (d / 2)]
  have hsin := sin_nonneg_of_nonneg_of_le_pi (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 2))
    (show d / 2 ≤ π by linarith only [hπ, pi_pos])
  have hchord : 2 * r * sin (d / 2) ≤ D := by
    apply (sq_le_sq₀ (by positivity) hD).mp
    calc (2 * r * sin (d / 2)) ^ 2 ≤
          (r - s) ^ 2 + 4 * (r * s) * sin (d / 2) ^ 2 := by
            nlinarith only [sq_nonneg (r - s),
              mul_nonneg (mul_nonneg hr (sub_nonneg.mpr hrs)) (sq_nonneg (sin (d / 2)))]
      _ = D ^ 2 := by rw [hsq]; linear_combination -(2 * r * s) * trig
  have hj : d / π ≤ sin (d / 2) := by
    simpa using mul_le_sin (x := d / 2) (by positivity) (by linarith only [hπ])
  rw [div_le_iff₀ pi_pos] at hj
  change r * d ≤ π / 2 * D
  linarith only [mul_le_mul_of_nonneg_left hj hr,
    mul_le_mul_of_nonneg_left hchord (half_pos pi_pos).le]

private theorem correction_lip_ordered (hshort : ∀ i, (G.edge i).length < π)
    (u v : Γ) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    |G.correction (rayPoint u r) - G.correction (rayPoint v s)| ≤
      ((1 + π) * G.profileBound) * dist (rayPoint u r) (rayPoint v s) := by
  let K := G.profileBound
  let D := dist (rayPoint u r) (rayPoint v s)
  have hD : 0 ≤ D := dist_nonneg
  have hK : 0 ≤ K := zero_le_one.trans G.one_le_profileBound
  obtain ⟨hu₁, hu₂⟩ := G.height_bounds hshort u
  obtain ⟨hv₁, hv₂⟩ := G.height_bounds hshort v
  have hu : 0 ≤ G.height u := zero_le_one.trans hu₁
  have hv : 0 ≤ G.height v := zero_le_one.trans hv₁
  have hs := hr.trans hrs
  rw [G.correction_rayPoint _ hr, G.correction_rayPoint _ hs]
  change _ ≤ ((1 + π) * K) * D
  by_cases hπ : dist u v ≤ π
  · have hdr := abs_dist_sub_le (rayPoint u r) (rayPoint v s) apex
    simp only [dist_apex_right, rayPoint, radius_scale hr, radius_scale hs, radius_unitLift, mul_one]
      at hdr
    change |r - s| ≤ D at hdr
    have hang := smallRadius_mul_angle_le hr hrs hπ
    have ht := abs_sub_le (r * G.height u) (r * G.height v) (s * G.height v)
    rw [← mul_sub, abs_mul, abs_of_nonneg hr, ← sub_mul, abs_mul, abs_of_nonneg hv] at ht
    calc _ ≤ r * |G.height u - G.height v| + |r - s| * G.height v := ht
      _ ≤ r * ((2 * K) * dist u v) + D * K :=
        add_le_add (mul_le_mul_of_nonneg_left (G.height_lip hshort u v) hr) (mul_le_mul hdr hv₂ hv hD)
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hang (show 0 ≤ 2 * K by positivity)]
  · have hDval : D = r + s := by
      apply (sq_eq_sq₀ hD (add_nonneg hr hs)).mp
      rw [show D ^ 2 = _ from dist_sq_rayPoint u v hr hs, min_eq_left (le_of_not_ge hπ), cos_pi]
      ring
    have ht := abs_sub_le (r * G.height u) 0 (s * G.height v)
    simp only [sub_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hr hu),
      abs_of_nonneg (mul_nonneg hs hv)] at ht
    rw [hDval]
    linarith only [ht, mul_le_mul_of_nonneg_left hu₂ hr, mul_le_mul_of_nonneg_left hv₂ hs,
      mul_nonneg (mul_nonneg pi_pos.le hK) (add_nonneg hr hs)]

theorem correction_lip (hshort : ∀ i, (G.edge i).length < π) (p q : PhysicalCone Γ) :
    |G.correction p - G.correction q| ≤
      ((1 + π) * G.profileBound) * dist p q := by
  rcases isEmpty_or_nonempty Γ with he | hne
  · have hap (z : PhysicalCone Γ) : z = apex := by
      rcases z with ⟨a | ⟨u, r⟩⟩
      · cases a
        rfl
      · exact (he.false u).elim
    simp [hap p, hap q]
  · obtain ⟨o⟩ := hne
    rcases le_total (radius p) (radius q) with h | h
    · simpa only [rayPoint_coords] using G.correction_lip_ordered hshort
        (baseWithDefault o p) (baseWithDefault o q) (radius_nonneg p) h
    · simpa only [rayPoint_coords, abs_sub_comm (G.correction q), dist_comm q p] using
        G.correction_lip_ordered hshort (baseWithDefault o q) (baseWithDefault o p) (radius_nonneg q) h

theorem split_lip_ball (hshort : ∀ i, (G.edge i).length < π) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ w p q : PhysicalCone Γ,
      radius w ≤ R → radius p ≤ R → radius q ≤ R →
      |G.incoming w p - G.incoming w q| ≤ L * dist p q ∧
      |G.outgoing w p - G.outgoing w q| ≤ L * dist p q := by
  let C := (1 + π) * G.profileBound
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans G.one_le_profileBound)
  have hM := G.coefficient_nonneg
  let K := 1 + G.coefficient * C
  have hK : 0 ≤ K := add_nonneg zero_le_one (mul_nonneg hM hC)
  refine ⟨R * (2 + K), by positivity, ?_⟩
  intro w p q hw hp hq
  have hrw := radius_nonneg w
  have hr : |radius p - radius q| ≤ dist p q := by
    simpa only [dist_apex_right] using abs_dist_sub_le p q apex
  have hin : |G.incoming w p - G.incoming w q| ≤ R * K * dist p q := by
    change |radius w * _ - radius w * _| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg hrw,
      show radius p + G.coefficient * G.correction p - (radius q + G.coefficient * G.correction q) =
        (radius p - radius q) + G.coefficient * (G.correction p - G.correction q) by ring]
    have h := abs_add_le (radius p - radius q) (G.coefficient * (G.correction p - G.correction q))
    rw [abs_mul, abs_of_nonneg hM] at h
    have hs := h.trans (add_le_add hr (mul_le_mul_of_nonneg_left (G.correction_lip hshort p q) hM))
    change _ ≤ dist p q + G.coefficient * (C * dist p q) at hs
    rw [show dist p q + G.coefficient * (C * dist p q) = K * dist p q by dsimp [K]; ring] at hs
    simpa only [mul_assoc] using mul_le_mul hw hs (abs_nonneg _) hR
  have near (z : PhysicalCone Γ) (hz : radius z ≤ R) : dist z w ≤ 2 * R := by
    have h := dist_triangle z apex w
    rw [dist_apex_right, dist_apex_left] at h
    linarith
  have hf : |dist p w ^ 2 / 2 - dist q w ^ 2 / 2| ≤ 2 * R * dist p q := by
    rw [← sub_div, sq_sub_sq, abs_div, abs_mul, abs_of_nonneg (add_nonneg dist_nonneg dist_nonneg)]
    have hsum : dist p w + dist q w ≤ 4 * R := by linarith only [near p hp, near q hq]
    have hprod := mul_le_mul hsum (abs_dist_sub_le p q w) (abs_nonneg _) (by positivity : 0 ≤ 4 * R)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith only [hprod]
  refine ⟨by linarith only [hin, mul_nonneg hR (dist_nonneg (x := p) (y := q))], ?_⟩
  unfold outgoing
  rw [show dist p w ^ 2 / 2 - G.incoming w p - (dist q w ^ 2 / 2 - G.incoming w q) =
    (dist p w ^ 2 / 2 - dist q w ^ 2 / 2) - (G.incoming w p - G.incoming w q) by ring]
  have h := abs_sub_le (dist p w ^ 2 / 2 - dist q w ^ 2 / 2) 0 (G.incoming w p - G.incoming w q)
  simp only [sub_zero, zero_sub, abs_neg] at h
  linarith only [h, hf, hin]

end CurvatureSign.GraphCone.FiniteMetricLink
