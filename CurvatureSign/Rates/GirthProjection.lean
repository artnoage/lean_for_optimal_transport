module

public import CurvatureSign.Rates.GirthHull
public import EVIPaper.Found.G.ConeGeodesicCorrespondence
public import EVIPaper.Found.G.PhysicalBallCone

/-!
# Shortest angular paths in apex-avoiding sublevels

The directions of a weakly convex cone set in an open hemisphere are
geodesic for the original link distance. The set need not be closed in
the link, and the original graph may have diameter greater than π.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ]

/-- Every chord whose directions lie in a subspace lifts through the cone
isometry of that subspace, without imposing conditions off the interval. -/
private theorem lift_chord_to_directions {K : Set (PhysicalCone Γ)} {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) (hK : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ K) :
    ∃ ζ : ℝ → PhysicalCone (coneDirections K), IsGeodesic ζ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, subtypeInclusion (ζ t) = γ t := by
  classical
  have pre (p : PhysicalCone Γ) (hp : p ∈ K) :
      ∃ q : PhysicalCone (coneDirections K), subtypeInclusion q = p := by
    rcases p with ⟨_ | ⟨u, r⟩⟩
    · exact ⟨apex, rfl⟩
    · exact ⟨positive (⟨u, ⟨r, hp⟩⟩, r), rfl⟩
  let ζ (t : ℝ) := if ht : t ∈ Icc (0 : ℝ) 1 then (pre _ (hK t ht)).choose else apex
  have him (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : subtypeInclusion (ζ t) = γ t := by
    simpa only [ζ, dite_eq_left ht] using (pre _ (hK t ht)).choose_spec
  refine ⟨ζ, ⟨fun s hs t ht ↦ ?_⟩, him⟩
  have hi := isometry_subtypeInclusion (coneDirections K)
  rw [← hi.dist_eq (ζ s) (ζ t), ← hi.dist_eq (ζ 0) (ζ 1), him _ hs, him _ ht,
    him _ zero_mem_unit, him _ one_mem_unit, hγ.dist_eq s hs t ht]

/-- Use the actual angles of the link when projecting cone chords in a set
of angular diameter less than π. At coincident directions the constant
angular path suffices. -/
theorem coneDirections_geodesic {K : Set (PhysicalCone Γ)} (hK : HasChordsIn K)
    (hπ : ∀ u v : coneDirections K, dist u v < π) : GeodesicSpace (coneDirections K) := by
  constructor
  intro u v
  by_cases huv : u = v
  · subst v
    exact ⟨fun _ ↦ u, ⟨isGeodesic_const _, rfl, rfl⟩⟩
  obtain ⟨r, hr⟩ := u.property
  obtain ⟨s, hs⟩ := v.property
  obtain ⟨γ, hγ, hstay⟩ := hK _ hr _ hs
  obtain ⟨ζ, hζ, him⟩ := lift_chord_to_directions hγ.1 hstay
  let C := metricConeOfDiam u (fun i j ↦ (hπ i j).le)
  have hscale (d : Ioi (0 : ℝ)) (w : coneDirections K) :
      subtypeInclusion (C.scale d w) = positive ((w : Γ), d) := by
    change subtypeInclusion (scale (d : ℝ) (unitLift w)) = _
    rw [unitLift, scale_positive d.2]
    change positive ((w : Γ), ⟨(d : ℝ) * 1, _⟩) = positive ((w : Γ), d)
    simp
  have hi := (isometry_subtypeInclusion (coneDirections K)).injective
  have hend : IsGeodesicBetween ζ (C.scale r u) (C.scale s v) :=
    ⟨hζ, hi ((him _ zero_mem_unit).trans (hγ.2.1.trans (hscale r u).symm)),
      hi ((him _ one_mem_unit).trans (hγ.2.2.trans (hscale s v).symm))⟩
  obtain ⟨σ, hσ, _⟩ := C.project_positive_geodesic r.2 s.2 (dist_pos.mpr huv) (hπ u v) hend
  exact ⟨σ, hσ⟩

/-- A sublevel avoiding the apex carries ambient shortest angular paths, and
all such paths with images in the angular closure agree for given endpoints. -/
theorem FiniteMetricLink.directions_of_apex_avoiding (G : FiniteMetricLink Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {K : Set (PhysicalCone Γ)}
    (hclosed : IsClosed K) (hne : K.Nonempty) (hK : HasChordsIn K) (ho : apex ∉ K) :
    GeodesicSpace (coneDirections K) ∧ ∀ {u v : Γ} {σ ζ : ℝ → Γ},
      IsGeodesicBetween σ u v → IsGeodesicBetween ζ u v →
      σ '' Icc 0 1 ⊆ closure (coneDirections K) → ζ '' Icc 0 1 ⊆ closure (coneDirections K) →
      EqOn σ ζ (Icc 0 1) := by
  obtain ⟨q, _, hs⟩ := G.supporting_hemisphere hclosed hne hK ho
  have hang (u : coneDirections K) : dist (u : Γ) q.1 < π/2 := by
    obtain ⟨r, hr⟩ := u.property
    rw [dist_comm]
    exact (hs (positive ((u : Γ), r)) hr).2
  constructor
  · apply coneDirections_geodesic hK
    intro u v
    change dist (u : Γ) (v : Γ) < π
    linarith only [dist_triangle_right (u : Γ) (v : Γ) q.1, hang u, hang v]
  · intro u v σ ζ hσ hζ h₁ h₂
    by_contra hd
    exact ho (G.apex_mem_of_angular_bigon hg hclosed hne hK ⟨u, v, σ, ζ, hσ, hζ, hd, h₁, h₂⟩)

/-- The two arms have positive, possibly different lengths. Both shorten
the distance to the observer by their full length when leaving the centre. -/
structure OppositeDescents (c z u v : Γ) : Prop where
  left_pos : 0 < dist u z
  right_pos : 0 < dist v z
  left : dist c u + dist u z = dist c z
  right : dist c v + dist v z = dist c z
  across : dist u v = dist u z + dist v z

theorem OppositeDescents.distinct_paths {c z u v : Γ} (H : OppositeDescents c z u v)
    (hg : GeodesicSpace Γ) :
    ∃ γ η : ℝ → Γ, IsGeodesicBetween γ c z ∧ IsGeodesicBetween η c z ∧
      ¬ EqOn γ η (Icc 0 1) := by
  obtain ⟨γ, hγ, hu⟩ := exists_geodesic_through_of_dist_add hg H.left
  obtain ⟨η, hη, hv⟩ := exists_geodesic_through_of_dist_add hg H.right
  have hl : 0 < dist c z := by linarith only [H.left, H.left_pos, dist_nonneg (x := c) (y := u)]
  have hx {w : Γ} (hw : dist c w + dist w z = dist c z) : dist c w / dist c z ∈ Icc 0 1 :=
    ⟨div_nonneg dist_nonneg hl.le, (div_le_one hl).mpr (by linarith only [hw, dist_nonneg (x := w) (y := z)])⟩
  refine ⟨γ, η, hγ, hη, fun he ↦ ?_⟩
  have hd := hγ.1.dist_eq _ (hx H.left) _ (hx H.right)
  rw [hu, he (hx H.right), hv, hγ.2.1, hγ.2.2, ← sub_div, abs_div, abs_of_pos hl,
    div_mul_cancel₀ _ hl.ne', H.across] at hd
  rcases le_total (dist c u) (dist c v) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hd
    linarith only [hd, H.left, H.right, H.right_pos]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hd
    linarith only [hd, H.left, H.right, H.left_pos]

/-- In an apex-avoiding sublevel the ambient shortest paths can be
constructed *inside* its directions. Thus opposite descents witnessed
there force the apex, even when the two arm lengths differ. -/
theorem FiniteMetricLink.apex_mem_of_opposite_descents (G : FiniteMetricLink Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {K : Set (PhysicalCone Γ)}
    (hclosed : IsClosed K) (hne : K.Nonempty) (hK : HasChordsIn K) {c z u v : Γ}
    (hc : c ∈ coneDirections K) (hz : z ∈ coneDirections K) (hu : u ∈ coneDirections K)
    (hv : v ∈ coneDirections K) (H : OppositeDescents c z u v) : apex ∈ K := by
  by_contra ho
  obtain ⟨hgeo, hunique⟩ := G.directions_of_apex_avoiding hg hclosed hne hK ho
  have H' : OppositeDescents (⟨c, hc⟩ : coneDirections K) ⟨z, hz⟩ ⟨u, hu⟩ ⟨v, hv⟩ :=
    ⟨H.left_pos, H.right_pos, H.left, H.right, H.across⟩
  obtain ⟨γ, η, hγ, hη, hne'⟩ := H'.distinct_paths hgeo
  let inc (x : coneDirections K) := (x : Γ)
  have liftPath {σ : ℝ → coneDirections K}
      (hσ : IsGeodesicBetween σ ⟨c, hc⟩ ⟨z, hz⟩) :
      IsGeodesicBetween (inc ∘ σ) c z :=
    ⟨⟨hσ.1.dist_eq⟩, congrArg inc hσ.2.1, congrArg inc hσ.2.2⟩
  have sub (σ : ℝ → coneDirections K) : (inc ∘ σ) '' Icc 0 1 ⊆ closure (coneDirections K) := by
    rintro _ ⟨t, _, rfl⟩
    exact subset_closure (σ t).property
  have he := hunique (liftPath hγ) (liftPath hη) (sub γ) (sub η)
  exact hne' (fun _ ht ↦ Subtype.ext (he ht))

end CurvatureSign.GraphCone
