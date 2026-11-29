module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalChordExplicit
public import EVIPaper.Found.G.PhysicalChordGeodesic
import Mathlib.Analysis.Normed.Module.Convex

/-! Author: codex. Squared physical-cone distance to an observer on a Euclidean
base, along a geodesic with positive endpoint radii and three bases in a common ball. -/

@[expose] public section
namespace EVIPaper.PhysicalCone

open Set Sec2 Sec3

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In a common ball of radius less than π/2, one planar chord represents the speed,
positive radius floor and squared observer cost on the entire cone geodesic. -/
theorem exists_geodesic_observer_chord (o : E) {γ : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (z : PhysicalCone E) {m D : ℝ}
    (hm : 0 < m) (hD : D < Real.pi / 2)
    (h₀ : m ≤ radius (γ 0)) (h₁ : m ≤ radius (γ 1))
    (hb₀ : baseWithDefault o (γ 0) ∈ Metric.closedBall o D)
    (hb₁ : baseWithDefault o (γ 1) ∈ Metric.closedBall o D)
    (hb₂ : baseWithDefault o z ∈ Metric.closedBall o D) :
    ∃ (p₀ p₁ : ℂ) (b e : E), (e = 0 ∨ ‖e‖ = 1) ∧ 0 < m * Real.cos D ∧
      (∀ t ∈ Icc (0 : ℝ) 1, m * Real.cos D ≤ (seg p₀ p₁ t).re) ∧
      dist p₀ p₁ ^ 2 = dist (γ 0) (γ 1) ^ 2 ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      dist (γ t) z ^ 2 = ‖seg p₀ p₁ t‖ ^ 2 + radius z ^ 2 -
        2 * radius z * (‖seg p₀ p₁ t‖ * Real.cos ‖b + (seg p₀ p₁ t).arg • e‖) := by
  let x₀ := baseWithDefault o (γ 0)
  let x₁ := baseWithDefault o (γ 1)
  let x₂ := baseWithDefault o z
  let θ := dist x₀ x₁
  let e := θ⁻¹ • (x₁ - x₀)
  let b := x₀ + (θ / 2) • e - x₂
  let p₀ := polar (-(θ / 2)) (radius (γ 0))
  let p₁ := polar (θ / 2) (radius (γ 1))
  have hdiam {x y : E} (hx : x ∈ Metric.closedBall o D) (hy : y ∈ Metric.closedBall o D) :
      dist x y ≤ 2 * D := by
    have hh := dist_triangle_right x y o
    linarith only [hh, Metric.mem_closedBall.mp hx, Metric.mem_closedBall.mp hy]
  have hθ : θ ≤ 2 * D := hdiam hb₀ hb₁
  have hθ₀ : 0 ≤ θ := dist_nonneg
  have hθπ : θ < Real.pi := by linarith
  have ha : 0 < m * Real.cos D :=
    mul_pos hm (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hD⟩)
  have he : e = 0 ∨ ‖e‖ = 1 := by
    by_cases h : θ = 0
    · left
      simp [e, h]
    · right
      have hn : ‖x₁ - x₀‖ = θ := (dist_eq_norm x₁ x₀).symm.trans (dist_comm _ _)
      dsimp only [e]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hθ₀), hn,
        inv_mul_cancel₀ h]
  have hfloor (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      m * Real.cos D ≤ (seg p₀ p₁ t).re :=
    centeredChord_re_lower hm.le h₀ h₁ hθ₀ (by linarith) hD ht
  have hlen : dist p₀ p₁ ^ 2 = dist (γ 0) (γ 1) ^ 2 := by
    rw [dist_sq_baseWithDefault o (γ 0) (γ 1)]
    change dist (polar (-(θ / 2)) _) (polar (θ / 2) _) ^ 2 = _ - _ * Real.cos (min θ Real.pi)
    rw [dist_polar_sq, show -(θ / 2) - θ / 2 = -θ by ring, Real.cos_neg, min_eq_left hθπ.le]
  refine ⟨p₀, p₁, b, e, he, ha, hfloor, hlen, ?_⟩
  intro t ht
  obtain ⟨_, hr, hx⟩ := geodesic_centeredChord_coordinates o hγ (hm.trans_le h₀)
    (hm.trans_le h₁) hθπ ht
  change radius (γ t) = ‖seg p₀ p₁ t‖ at hr
  change baseWithDefault o (γ t) = x₀ + ((seg p₀ p₁ t).arg + θ / 2) • e at hx
  have hseg := geodesic_centeredChord_base_mem_segment o hγ (hm.trans_le h₀)
    (hm.trans_le h₁) hθπ ht
  have hdist := hdiam ((convex_closedBall o D).segment_subset hb₀ hb₁ hseg) hb₂
  have hcut : dist (baseWithDefault o (γ t)) x₂ < Real.pi := by linarith
  have hbase : dist (baseWithDefault o (γ t)) x₂ = ‖b + (seg p₀ p₁ t).arg • e‖ := by
    rw [dist_eq_norm, hx, add_smul]
    dsimp only [b]
    congr 1
    abel
  rw [dist_sq_baseWithDefault o (γ t) z]
  change _ - _ * Real.cos (min (dist (baseWithDefault o (γ t)) x₂) Real.pi) = _
  rw [min_eq_left hcut.le, hbase, hr]
  ring

/-- G7. For every constant-speed physical-cone geodesic, endpoint radii at least
`m > 0`, observer radius at most `M`, and three bases in a closed ball of radius
`D < π/2` give the semiconcavity constant `1 + 2*M/(m*cos D)` for half the
squared distance. The observer may be the apex. -/
theorem concaveOn_half_dist_sq_geodesic (o : E) {γ : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (z : PhysicalCone E) {m M D : ℝ}
    (hm : 0 < m) (hD : D < Real.pi / 2)
    (h₀ : m ≤ radius (γ 0)) (h₁ : m ≤ radius (γ 1)) (hR : radius z ≤ M)
    (hb₀ : baseWithDefault o (γ 0) ∈ Metric.closedBall o D)
    (hb₁ : baseWithDefault o (γ 1) ∈ Metric.closedBall o D)
    (hb₂ : baseWithDefault o z ∈ Metric.closedBall o D) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ dist (γ t) z ^ 2 / 2 -
      ((1 + 2 * M / (m * Real.cos D)) / 2 * dist (γ 0) (γ 1) ^ 2) * t ^ 2) := by
  obtain ⟨p₀, p₁, b, e, he, ha, hfloor, hlen, hcost⟩ :=
    exists_geodesic_observer_chord o hγ z hm hD h₀ h₁ hb₀ hb₁ hb₂
  have hc := PhysicalChord.concaveOn_affineComplex_cost p₀ p₁ b e he ha (radius_nonneg z) hR hfloor
  apply hc.congr
  intro t ht
  dsimp only
  rw [← hcost t ht, hlen]

/-- Three-time form of G7, with the actual squared cone distance between the two
comparison times. The two times may occur in either order or coincide. -/
theorem dist_sq_interpolation_bound (o : E) {γ : ℝ → PhysicalCone E}
    (hγ : IsGeodesic γ) (z : PhysicalCone E) {m M D : ℝ}
    (hm : 0 < m) (hD : D < Real.pi / 2)
    (h₀ : m ≤ radius (γ 0)) (h₁ : m ≤ radius (γ 1)) (hR : radius z ≤ M)
    (hb₀ : baseWithDefault o (γ 0) ∈ Metric.closedBall o D)
    (hb₁ : baseWithDefault o (γ 1) ∈ Metric.closedBall o D)
    (hb₂ : baseWithDefault o z ∈ Metric.closedBall o D)
    {s t u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) :
    (1 - u) * dist (γ s) z ^ 2 + u * dist (γ t) z ^ 2 ≤
      dist (γ ((1 - u) * s + u * t)) z ^ 2 +
        (1 + 2 * M / (m * Real.cos D)) * u * (1 - u) * dist (γ s) (γ t) ^ 2 := by
  have hc := concaveOn_half_dist_sq_geodesic o hγ z hm hD h₀ h₁ hR hb₀ hb₁ hb₂
  have h := hc.2 hs ht (sub_nonneg.mpr hu.2) hu.1 (by ring)
  simp only [smul_eq_mul] at h
  rw [hγ.dist_sq hs ht]
  linear_combination 2 * h

end EVIPaper.PhysicalCone
