module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.Subdomain
public import EVIPaper.Found.G.PhysicalScaling
public import EVIPaper.Found.G.GramAngles
import Mathlib.Tactic

/-! codex. The physical cone on a base of diameter at most π realizes the
abstract metric cone. Cones over all metric subspaces include isometrically. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open Real Sec2 Sec5 Set

variable {X : Type*} [MetricSpace X]

/-- Realize the metric-cone structure on the actual physical cone. A base
point represents the apex, including when the radius is chosen to be zero. -/
noncomputable def metricConeOfDiam (o : X) (hπ : ∀ a b : X, dist a b ≤ π) :
    MetricCone X (PhysicalCone X) where
  scale r x := scale r (unitLift x)
  dist_le_pi := hπ
  dist_sq r s x y hr hs := by
    rcases hr.eq_or_lt with rfl | hr
    · simp [radius_scale hs]
    rcases hs.eq_or_lt with rfl | hs
    · simp [radius_scale hr.le]
    rw [unitLift, unitLift, scale_positive hr, scale_positive hs, dist_sq]
    change (r * 1) ^ 2 + (s * 1) ^ 2 - 2 * (r * 1) * (s * 1) * cos (min (dist x y) π) = _
    simp only [mul_one, min_eq_left (hπ x y)]
  exists_rep z := by
    rcases z with ⟨a | q⟩
    · cases a
      exact ⟨0, o, le_rfl, scale_zero _⟩
    · refine ⟨q.2, q.1, q.2.2.le, ?_⟩
      change scale (q.2 : ℝ) (unitLift q.1) = positive q
      rw [unitLift, scale_positive q.2.2]
      exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _)))

@[simp] theorem metricConeOfDiam_scale (o : X) (hπ : ∀ a b : X, dist a b ≤ π)
    (r : ℝ) (x : X) : (metricConeOfDiam o hπ).scale r x = scale r (unitLift x) := rfl

@[simp] theorem metricConeOfDiam_apex [Nonempty X] (o : X) (hπ : ∀ a b : X, dist a b ≤ π) :
    (metricConeOfDiam o hπ).apex = apex := scale_zero _

@[simp] theorem metricConeOfDiam_radius [Nonempty X] (o : X) (hπ : ∀ a b : X, dist a b ≤ π)
    (z : PhysicalCone X) : (metricConeOfDiam o hπ).radius z = radius z := by
  rw [MetricCone.radius, metricConeOfDiam_apex, dist_apex_right]

/-- The underlying map from the cone over a subtype preserves distances at every
radius and across the angular cutoff. The subset may be empty. -/
theorem isometry_subtypeInclusion (s : Set X) : Isometry (subtypeInclusion (s := s)) := by
  apply isometry_iff_dist_eq.mpr
  rintro ⟨_ | _⟩ ⟨_ | _⟩ <;> rfl

omit [MetricSpace X] in
@[simp] theorem subtypeInclusion_unitLift {s : Set X} (x : s) :
    subtypeInclusion (unitLift x) = unitLift (x : X) := rfl

omit [MetricSpace X] in
@[simp] theorem subtypeInclusion_apex (s : Set X) :
    subtypeInclusion (apex : PhysicalCone s) = (apex : PhysicalCone X) := rfl

/-- The intrinsic distances on a closed ball of radius π/4 are bounded by π/2. -/
theorem closedBall_baseDiamLeHalfPi (x : X) : BaseDiamLeHalfPi (Metric.closedBall x (π/4)) := by
  intro a b
  change dist (a : X) (b : X) ≤ π/2
  have h₁ := Metric.mem_closedBall.mp a.2
  have h₂ := Metric.mem_closedBall.mp b.2
  linarith only [h₁, h₂, dist_triangle_right (a : X) (b : X) x]

/-- The actual physical cone over the π/4 ball used to localize a finite family
of geodesics from x in a metric base of arbitrary diameter. -/
noncomputable def metricConeClosedBall (x : X) :
    MetricCone (Metric.closedBall x (π/4)) (PhysicalCone (Metric.closedBall x (π/4))) :=
  metricConeOfDiam ⟨x, Metric.mem_closedBall_self (by positivity)⟩
    (fun a b ↦ (closedBall_baseDiamLeHalfPi x a b).trans (by linarith only [pi_pos]))

@[simp] theorem metricConeClosedBall_scale (x : X) (r : ℝ) (b : Metric.closedBall x (π/4)) :
    (metricConeClosedBall x).scale r b = scale r (unitLift b) := rfl

/-- The Gram condition for the ambient cone at a unit point pulls back to the
cone over every metric subspace containing its base. -/
theorem gramLAC_subtype_unitLift {m : ℕ} {s : Set X} (b : s)
    (h : GramLAC m (unitLift (b : X))) : GramLAC m (unitLift b) :=
  GramLAC.of_isometry (isometry_subtypeInclusion s) h

end EVIPaper.PhysicalCone
