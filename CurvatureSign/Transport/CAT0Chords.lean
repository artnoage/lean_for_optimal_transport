module

public import CurvatureSign.Metric.Split

/-!
# Measurable particle interpolation on a CAT(0) base

The two-arm CAT(0) comparison implies uniqueness and Busemann convexity of
ordinary chords. The point at a fixed time is therefore Lipschitz in the
pair of endpoints. The squared distance to an anchor has the Euclidean
upper bound with the actual squared endpoint distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set EVIPaper EVIPaper.Sec2
open scoped NNReal

variable {Y : Type*} [MetricSpace Y]

/-- At the same fraction of two chords from one point the distance is at
most that fraction of the distance between their endpoints. -/
theorem cat0_common_origin (H : CAT0On (univ : Set Y))
    {x y z : Y} {γ η : ℝ → Y} (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x z)
    {t : ℝ} (ht : t ∈ Icc 0 1) : dist (γ t) (η t) ≤ t*dist y z := by
  have B := H γ η hγ.1 hη.1 (hγ.2.1.trans hη.2.1.symm) (mem_univ _) (mem_univ _) (mem_univ _)
    t ht t ht
  rw [hγ.2.1,hη.2.1,hγ.2.2,hη.2.2] at B
  exact le_of_sq_le_sq (by nlinarith only [B]) (mul_nonneg ht.1 dist_nonneg)

/-- In a CAT(0) base all chords with the same endpoints agree on the whole
unit interval. -/
theorem cat0_chord_unique (H : CAT0On (univ : Set Y))
    {x y : Y} {γ η : ℝ → Y} (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y) :
    EqOn γ η (Icc 0 1) := by
  intro t ht
  exact dist_le_zero.mp (by simpa using cat0_common_origin H hγ hη ht)

variable [GeodesicSpace Y]

/-- A chosen ordinary particle chord. Under CAT(0) its values on the unit
interval are independent of this choice. -/
noncomputable def baseChord (x y : Y) : ℝ → Y := (GeodesicSpace.exists_geodesic x y).choose

theorem baseChord_between (x y : Y) : IsGeodesicBetween (baseChord x y) x y :=
  (GeodesicSpace.exists_geodesic x y).choose_spec

/-- Busemann convexity for arbitrary geodesic choices. -/
theorem cat0_chord_distance (H : CAT0On (univ : Set Y)) {x y u v : Y} {γ η : ℝ → Y}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η u v) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist (γ t) (η t) ≤ (1-t)*dist x u+t*dist y v := by
  let β := baseChord x v
  have hβ := baseChord_between x v
  have B := cat0_common_origin H hγ hβ ht
  have ht' : 1-t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr ht.2,sub_le_self _ ht.1⟩
  have C := cat0_common_origin H hβ.reverse hη.reverse ht'
  simp only [sub_sub_cancel] at C
  have T := dist_triangle (γ t) (β t) (η t)
  linarith only [B,C,T]

/-- The selected particle at a fixed time is 1-Lipschitz in the usual
maximum metric on the pair of endpoints, hence Borel measurable. -/
theorem cat0_endpoint_lipschitz (H : CAT0On (univ : Set Y)) {t : ℝ} (ht : t ∈ Icc 0 1) :
    LipschitzWith 1 (fun p : Y × Y ↦ baseChord p.1 p.2 t) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  have B := cat0_chord_distance H (baseChord_between p.1 p.2) (baseChord_between q.1 q.2) ht
  rw [NNReal.coe_one,one_mul,Prod.dist_eq]
  have h₀ := mul_le_mul_of_nonneg_left (le_max_left (dist p.1 q.1) (dist p.2 q.2)) (sub_nonneg.mpr ht.2)
  have h₁ := mul_le_mul_of_nonneg_left (le_max_right (dist p.1 q.1) (dist p.2 q.2)) ht.1
  linarith only [B,h₀,h₁]

/-- The CAT(0) point-on-side inequality for any anchor and any geodesic. -/
theorem cat0_anchor_sq (H : CAT0On (univ : Set Y)) (a : Y) {x y : Y} {γ : ℝ → Y}
    (hγ : IsGeodesicBetween γ x y) {t : ℝ} (ht : t ∈ Icc 0 1) :
    dist a (γ t)^2 ≤ (1-t)*dist a x^2+t*dist a y^2-t*(1-t)*dist x y^2 := by
  have hη := baseChord_between x a
  have B := H γ (baseChord x a) hγ.1 hη.1 (hγ.2.1.trans hη.2.1.symm)
    (mem_univ _) (mem_univ _) (mem_univ _) t ht 1 one_mem_unit
  rw [hγ.2.1,hγ.2.2,hη.2.1,hη.2.2,dist_comm (γ t) a,dist_comm x a,dist_comm y a] at B
  linarith only [B]

end CurvatureSign.Transport

