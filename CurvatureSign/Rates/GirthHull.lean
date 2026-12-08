module

public import CurvatureSign.Rates.GirthHemisphere
public import CurvatureSign.Rates.GirthSublevel

/-!
# From two angular paths in a sublevel closure to the apex energy estimate

The paths may be limits of angular projections of comparison chords. Only
their link images must lie in the closed set of limiting directions.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone
open scoped ENNReal

variable {Γ : Type*} [MetricSpace Γ]

/-- Directions realized with strictly positive radius. -/
def coneDirections (K : Set (PhysicalCone Γ)) : Set Γ :=
  {v | ∃ r : Ioi (0 : ℝ), positive (v,r) ∈ K}

/-- Two distinct ambient shortest angular paths with common endpoints whose
images lie in the closure of the directions of the set. -/
def HasAngularBigon (K : Set (PhysicalCone Γ)) : Prop :=
  ∃ x y : Γ, ∃ γ η : ℝ → Γ, IsGeodesicBetween γ x y ∧ IsGeodesicBetween η x y ∧
    ¬ EqOn γ η (Icc 0 1) ∧ γ '' Icc 0 1 ⊆ closure (coneDirections K) ∧
    η '' Icc 0 1 ⊆ closure (coneDirections K)

/-- On a link of girth greater than π, a nonempty, weakly geodesically
convex closed set supporting such angular paths must contain the cone apex. -/
theorem FiniteMetricLink.apex_mem_of_angular_bigon (G : FiniteMetricLink Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {K : Set (PhysicalCone Γ)}
    (hclosed : IsClosed K) (hne : K.Nonempty) (hchord : HasChordsIn K) (H : HasAngularBigon K) :
    apex ∈ K := by
  by_contra ho
  obtain ⟨q, _, hsupport⟩ := G.supporting_hemisphere hclosed hne hchord ho
  have hsub : closure (coneDirections K) ⊆ Metric.closedBall q.1 (π/2) := by
    apply closure_minimal _ Metric.isClosed_closedBall
    rintro v ⟨r, hr⟩
    have h := (hsupport (positive (v,r)) hr).2
    change dist q.1 v < π/2 at h
    simpa only [Metric.mem_closedBall, dist_comm v q.1] using h.le
  obtain ⟨x, y, γ, η, hγ, hη, hne', h₁, h₂⟩ := H
  exact hne' (G.paths_eq_in_hemisphere hg hγ hη
    (fun t ht ↦ hsub (h₁ ⟨t, ht, rfl⟩)) (fun t ht ↦ hsub (h₂ ⟨t, ht, rfl⟩)))

/-- The least common finite shifted level of the three named finite-energy
points. Its use below requires finiteness at each of them. -/
noncomputable def threePointShiftLevel (φ : PhysicalCone Γ → EReal) (ell : ℝ)
    (a x w : PhysicalCone Γ) : ℝ :=
  let ψ := fun p ↦ (φ p).toReal + ell / 2 * radius p ^ 2
  max (max (ψ a) (ψ x)) (ψ w)

omit [MetricSpace Γ] in
theorem threePointShiftLevel_contains {φ : PhysicalCone Γ → EReal} (hbot : NeverBot φ)
    {a x w : PhysicalCone Γ} (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ) (ell : ℝ) :
    let c := (threePointShiftLevel φ ell a x w : EReal)
    radialShift φ ell a ≤ c ∧ radialShift φ ell x ≤ c ∧ radialShift φ ell w ≤ c := by
  let ψ := fun p ↦ (φ p).toReal + ell / 2 * radius p ^ 2
  have hval {p : PhysicalCone Γ} (hp : p ∈ dom φ) : radialShift φ ell p = (ψ p : EReal) := by
    rw [radialShift, ← coe_toReal_of_mem_dom hbot hp, ← EReal.coe_add]
  dsimp only
  rw [hval ha, hval hx, hval hw, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
  exact ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
    le_max_right _ _⟩

theorem threePointShiftLevel_contains_chord {φ : PhysicalCone Γ → EReal} {lam ell : ℝ}
    (hbot : NeverBot φ) (hmod : 0 ≤ lam + ell) {a x w : PhysicalCone Γ}
    (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesicBetween γ x w) (hadm : EndpointInequality φ lam γ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    radialShift φ ell (γ t) ≤ (threePointShiftLevel φ ell a x w : EReal) := by
  obtain ⟨_, hx', hw'⟩ := threePointShiftLevel_contains hbot ha hx hw ell
  exact radialShift_chord_sublevel hbot hmod hγ hadm hx' hw' ht

/-- Removing the radial shift using the radius estimate costs at most
twice the radial modulus times the squared sum of the two distances. -/
theorem apex_energy_of_shiftLevel {φ : PhysicalCone Γ → EReal} {ell : ℝ} (hell : 0 ≤ ell)
    {a x w : PhysicalCone Γ}
    (ho : radialShift φ ell apex ≤ (threePointShiftLevel φ ell a x w : EReal))
    (hrad : max (max (radius a) (radius x)) (radius w) ≤ 2*(dist a x + dist x w)) :
    φ apex ≤ ((max (max (φ a).toReal (φ x).toReal) (φ w).toReal +
      2 * ell * (dist a x + dist x w) ^ 2 : ℝ) : EReal) := by
  let ψ := fun p ↦ (φ p).toReal + ell / 2 * radius p ^ 2
  simp only [radialShift, radius_apex, zero_pow (by decide : 2 ≠ 0), mul_zero,
    EReal.coe_zero, add_zero] at ho
  let d := dist a x + dist x w
  let m := max (max (φ a).toReal (φ x).toReal) (φ w).toReal
  have bound {p : PhysicalCone Γ} (hm : (φ p).toReal ≤ m) (hr : radius p ≤ 2*d) :
      ψ p ≤ m + 2*ell*d^2 := by
    have hsq := pow_le_pow_left₀ (radius_nonneg p) hr 2
    dsimp [ψ]
    linarith only [hm, mul_le_mul_of_nonneg_left hsq hell]
  obtain ⟨⟨hra, hrx⟩, hrw⟩ := max_le_iff.mp hrad |>.imp_left max_le_iff.mp
  apply ho.trans (EReal.coe_le_coe_iff.mpr ?_)
  exact max_le (max_le (bound ((le_max_left _ _).trans (le_max_left _ _)) hra)
    (bound ((le_max_right _ _).trans (le_max_left _ _)) hrx)) (bound (le_max_right _ _) hrw)

/-- Quantitative conclusion (e:hull) once the observer chord meets an
angular cut and the shifted sublevel carries the two limiting paths. -/
theorem ArclengthGraph.apex_energy_of_angular_bigon (G : ArclengthGraph Γ)
    (hg : ENNReal.ofReal π < linkGirth Γ) {φ : PhysicalCone Γ → EReal} {lam ell : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hφ : MSConvex φ lam)
    (hell : 0 ≤ ell) (hmod : 0 ≤ lam + ell) {a x w : PhysicalCone Γ}
    (ha : a ∈ dom φ) (hx : x ∈ dom φ) (hw : w ∈ dom φ)
    (o : Γ) {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x w)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hcut : IsAngularCut (baseWithDefault o a) (baseWithDefault o (γ t)))
    (H : HasAngularBigon {p | radialShift φ ell p ≤ (threePointShiftLevel φ ell a x w : EReal)}) :
    φ apex ≤ ((max (max (φ a).toReal (φ x).toReal) (φ w).toReal +
      2 * ell * (dist a x + dist x w) ^ 2 : ℝ) : EReal) := by
  let C := threePointShiftLevel φ ell a x w
  let K := {p | radialShift φ ell p ≤ (C : EReal)}
  have haK : a ∈ K := (threePointShiftLevel_contains hbot ha hx hw ell).1
  obtain ⟨F, _, _⟩ := G.exists_short_presentation pi_pos
  have ho : apex ∈ K := F.apex_mem_of_angular_bigon hg
    ((radialShift_lsc hlsc).isClosed_preimage (C : EReal)) ⟨a, haK⟩
    (radialShift_sublevel_hasChords hbot hφ hmod) H
  exact apex_energy_of_shiftLevel hell ho (radius_bounds_of_angular_cut o hg hγ ht hcut).2

end CurvatureSign.GraphCone
