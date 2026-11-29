module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Found.G.ConeBaseGeodesic
public import EVIPaper.Found.G.UnitChordObserverProfile
public import EVIPaper.Sec2.MeasureGeometry

/-! # Spherical geodesics obtained by projecting HK geodesics

Laschos–Mielke, Theorem 2.7 and Section 3. Unit probabilities have angular distance at
most π/2, so their HK geodesics do not pass through the cone apex.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec2

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

open Set

private theorem shk_dist_lt_pi (p q : SHKMeasure X) : dist p q < Real.pi :=
  (SHKMeasure.sphere.dist_le_pi_div_two p q).trans_lt (by linarith [Real.pi_pos])

/-- Proposition 2.5 for a geodesic of finite measures between two distinct probabilities.
The radius at angular time t is positive and the identity recovers the original HK point. -/
theorem shk_project_hk_geodesic [Nonempty X] {p q : SHKMeasure X} (hpq : p ≠ q)
    {γ : ℝ → HKMeasure X} (hγ : IsGeodesicBetween γ p.toHKMeasure q.toHKMeasure) :
    ∃ σ : ℝ → SHKMeasure X, IsGeodesicBetween σ p q ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      0 < UnitChord.radius (dist p q) t ∧
      SHKMeasure.metricCone.scale (UnitChord.radius (dist p q) t) (σ t) =
        γ (UnitChord.parameter (dist p q) t) := by
  have hunit (ν : SHKMeasure X) : SHKMeasure.metricCone.scale 1 ν = ν.toHKMeasure := by
    change HKMeasure.hkSpace.scale 1 ν.toHKMeasure = ν.toHKMeasure
    exact HKMeasure.hkSpace.scale_one _
  have hγ' : IsGeodesicBetween γ (SHKMeasure.metricCone.scale 1 p)
      (SHKMeasure.metricCone.scale 1 q) := by simpa only [hunit] using hγ
  obtain ⟨σ, hσ, hrep⟩ := SHKMeasure.metricCone.project_unit_geodesic hγ' (dist_pos.mpr hpq)
    (shk_dist_lt_pi p q)
  exact ⟨σ, hσ, fun t ht ↦ ⟨UnitChord.radius_pos dist_nonneg (shk_dist_lt_pi p q) ht, hrep t ht⟩⟩

/-- Conversely, every SHK geodesic between distinct probabilities is the normalized
angular reparametrization of a geodesic between the corresponding HK unit points. -/
theorem shk_lift_to_hk_geodesic [Nonempty X] {p q : SHKMeasure X} (hpq : p ≠ q)
    {σ : ℝ → SHKMeasure X} (hσ : IsGeodesicBetween σ p q) :
    ∃ γ : ℝ → HKMeasure X, IsGeodesicBetween γ p.toHKMeasure q.toHKMeasure ∧
      ∀ t ∈ Icc (0 : ℝ) 1, SHKMeasure.metricCone.scale (UnitChord.radius (dist p q) t) (σ t) =
        γ (UnitChord.parameter (dist p q) t) := by
  have hL := hσ.dist_endpoints.symm ▸ dist_pos.mpr hpq
  have hπ := hσ.dist_endpoints.symm ▸ shk_dist_lt_pi p q
  refine ⟨UnitChord.lift SHKMeasure.metricCone σ 1, ?_, ?_⟩
  · have h := UnitChord.isGeodesicBetween_lift_equal SHKMeasure.metricCone hσ.1 hL hπ zero_lt_one
    change IsGeodesicBetween _ (HKMeasure.hkSpace.scale 1 (σ 0).toHKMeasure)
      (HKMeasure.hkSpace.scale 1 (σ 1).toHKMeasure) at h
    simpa only [HKMeasure.hkSpace.scale_one, hσ.2.1, hσ.2.2] using h
  · intro t ht
    simpa only [hσ.dist_endpoints] using (UnitChord.lift_parameter SHKMeasure.metricCone hL hπ ht).symm

/-- Any geodesic HK measure space induces a geodesic SHK probability space. -/
theorem shk_geodesicSpace_of_hk [GeodesicSpace (HKMeasure X)] : GeodesicSpace (SHKMeasure X) := by
  by_cases h : Nonempty X
  · let : Nonempty X := h
    exact SHKMeasure.metricCone.base_geodesicSpace_of_lt_pi
      (fun p q ↦ (SHKMeasure.sphere.dist_le_pi_div_two p q).trans_lt (by linarith [Real.pi_pos]))
  · exact ⟨fun p _ ↦ (h (SHKMeasure.nonempty_iff.mp ⟨p⟩)).elim⟩

/-- The intrinsic SHK probability space of a closed convex Euclidean subdomain is
geodesic, also when the subdomain is unbounded or has empty interior. -/
theorem shk_geodesicSpace_closed_convex {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V] [CompleteSpace V]
    {S : Set V} (hS : IsClosed S) (hc : Convex ℝ S) :
    letI := hS.completeSpace_coe
    GeodesicSpace (SHKMeasure S) := by
  let _ := hS.completeSpace_coe
  let : GeodesicSpace (HKMeasure S) := hk_geodesicSpace_closed_convex hS hc
  exact shk_geodesicSpace_of_hk

end EVIPaper.Sec2
