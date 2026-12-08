module

public import CurvatureSign.GraphCones.ConeSpace
public import CurvatureSign.GraphCones.RadialFrame

/-!
# Radial confinement and supporting hemispheres on a metric cone

These are geometric steps in the confinement lemma of the girth-rate proof.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

/-- The weak set convexity needed for a finite sublevel of the shifted energy. -/
def HasChordsIn {X : Type*} [MetricSpace X] (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∃ γ : ℝ → X, IsGeodesicBetween γ x y ∧
    ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K

/-- A radius-minimizing initial point gives the Pythagorean inequality along
each chord on which it is a minimizer. -/
theorem radial_min_pythagorean {v y : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ v y)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1, radius v ≤ radius (γ t)) :
    dist v y ^ 2 + radius v ^ 2 ≤ radius y ^ 2 := by
  let B := radius y ^ 2 - radius v ^ 2 - dist v y ^ 2
  have hlim : Tendsto (fun t : ℝ ↦ B + t * dist v y ^ 2) (𝓝[>] 0) (𝓝 B) := by
    have hc : ContinuousAt (fun t : ℝ ↦ B + t * dist v y ^ 2) 0 := by fun_prop
    simpa only [zero_mul, add_zero] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hB : 0 ≤ B := by
    apply ge_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hsq := pow_le_pow_left₀ (radius_nonneg v) (hmin t ht') 2
    rw [radius_sq_on_segment hγ.1 ht', hγ.2.1, hγ.2.2] at hsq
    apply nonneg_of_mul_nonneg_right (a := t) _ ht.1
    dsimp [B]
    linarith only [hsq]
  dsimp [B] at hB
  linarith

/-- The supporting direction at a nearest point controls the radial projection
of every point in the set. This also supplies a common open hemisphere. -/
theorem FiniteMetricLink.supporting_hemisphere (G : FiniteMetricLink Γ)
    {K : Set (PhysicalCone Γ)} (hclosed : IsClosed K) (hne : K.Nonempty)
    (hchord : HasChordsIn K) (havoid : apex ∉ K) :
    ∃ q : Γ × Ioi (0 : ℝ), positive q ∈ K ∧ ∀ y ∈ K,
      (q.2 : ℝ) ≤ radialCoord q.1 y ∧ dist q.1 (baseWithDefault q.1 y) < π / 2 := by
  obtain ⟨p, hp⟩ := hne
  let S := Metric.closedBall (apex : PhysicalCone Γ) (radius p) ∩ K
  have hS : IsCompact S := (G.compact_apex_ball _).inter_right hclosed
  have hpS : p ∈ S := ⟨by simp [Metric.mem_closedBall, dist_apex_right], hp⟩
  obtain ⟨v, hv, hmin⟩ := hS.exists_isMinOn ⟨p, hpS⟩ continuous_radius.continuousOn
  have hleast (y : PhysicalCone Γ) (hy : y ∈ K) : radius v ≤ radius y := by
    by_cases h : radius y ≤ radius p
    · exact hmin ⟨by simpa only [Metric.mem_closedBall, dist_apex_right] using h, hy⟩
    · exact (hmin hpS).trans (le_of_not_ge h)
  rcases v with ⟨_ | q⟩
  · exact (havoid hv.2).elim
  have hvK : positive q ∈ K := hv.2
  refine ⟨q, hvK, fun y hy ↦ ?_⟩
  obtain ⟨γ, hγ, hK⟩ := hchord _ hvK y hy
  have hpy := radial_min_pythagorean hγ (fun t ht ↦ hleast _ (hK t ht))
  rw [dist_sq_frame, radius_positive] at hpy
  have hproj : (q.2 : ℝ) ≤ radialCoord q.1 y := by
    apply (le_of_mul_le_mul_left (a := 2 * (q.2 : ℝ)) _ (mul_pos zero_lt_two q.2.2))
    linarith only [hpy]
  refine ⟨hproj, ?_⟩
  by_contra! h
  have hangle : π / 2 ≤ rayAngle q.1 y :=
    le_min h (by linarith only [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le (rayAngle_mem q.1 y).2 hangle
  rw [cos_pi_div_two] at hc
  exact (q.2.2.trans_le hproj).not_ge (mul_nonpos_of_nonneg_of_nonpos (radius_nonneg y) hc)

/-- If the link angle between an anchor and a point of the observer chord is
at least a right angle, the four radii satisfy the bounds in (e:confine). -/
theorem radius_bounds_of_right_angle (o : Γ) {a x w : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ x w) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hangle : π / 2 ≤ dist (baseWithDefault o a) (baseWithDefault o (γ t))) :
    max (radius a) (radius (γ t)) ≤ dist a x + dist x w ∧
      max (max (radius a) (radius x)) (radius w) ≤ 2 * (dist a x + dist x w) := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le (min_le_right _ π)
    (le_min hangle (by linarith only [pi_pos]))
  rw [cos_pi_div_two] at hc
  have hsq := dist_sq_baseWithDefault o a (γ t)
  have hprod := mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg zero_le_two (radius_nonneg a)) (radius_nonneg (γ t))) hc
  have ha : radius a ≤ dist a (γ t) := (sq_le_sq₀ (radius_nonneg _) dist_nonneg).mp
    (by linarith only [hsq, hprod, sq_nonneg (radius (γ t))])
  have hz : radius (γ t) ≤ dist a (γ t) := (sq_le_sq₀ (radius_nonneg _) dist_nonneg).mp
    (by linarith only [hsq, hprod, sq_nonneg (radius a)])
  have hxz := hγ.1.dist_zero_left ht
  have hzw := hγ.1.dist_one_right ht
  rw [hγ.2.1, hγ.2.2] at hxz hzw
  have h₁ : dist x (γ t) ≤ dist x w := hxz.trans_le (mul_le_of_le_one_left dist_nonneg ht.2)
  have h₂ : dist (γ t) w ≤ dist x w := hzw.trans_le
    (mul_le_of_le_one_left dist_nonneg (sub_le_self _ ht.1))
  have hbound := (dist_triangle a x (γ t)).trans (add_le_add_right h₁ _)
  have hx := dist_triangle x (γ t) apex
  have hw := dist_triangle w (γ t) apex
  rw [dist_apex_right, dist_apex_right] at hx hw
  rw [dist_comm w (γ t)] at hw
  exact ⟨max_le (ha.trans hbound) (hz.trans hbound), max_le (max_le
    (by linarith only [ha, hbound, dist_nonneg (x := a) (y := x), dist_nonneg (x := x) (y := w)])
    (by linarith only [hx, hz, hbound, h₁, dist_nonneg (x := a) (y := x)]))
    (by linarith only [hw, hz, hbound, h₂, dist_nonneg (x := a) (y := x)])⟩

end CurvatureSign.GraphCone
