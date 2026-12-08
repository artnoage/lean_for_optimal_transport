module

public import CurvatureSign.Complexes.SimplicialTriangleAntipodes
public import CurvatureSign.Complexes.SimplicialLinkGeodesic

/-!
# Arclength coordinates on a short arc of one placed face

The two sine coefficients give a unit vector in the plane of the endpoint directions.
They are nonnegative on the closed interval, so every intermediate vector is inward.
The computed angles refer to the chosen face. Other faces may provide shortcuts
in the full component metric.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.FiniteEuclideanComplex

open Set Real EuclideanFace InnerProductGeometry
open scoped RealInnerProductSpace NNReal

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)
variable {o : K.Point} {s : K.Face} {u v : V → ℝ}

/-- The minor circular arc from one face direction to another, parametrized by angle. -/
noncomputable def faceArcVector (s : K.Face) (u v : V → ℝ) (t : ℝ) : V → ℝ :=
  let θ := K.faceAngle s u v
  (sin (θ-t)/sin θ) • u + (sin t/sin θ) • v

variable (hu : K.IsFaceUnitDirection o s u) (hv : K.IsFaceUnitDirection o s v)

include hu hv

/-- The Gram matrix of two represented unit vectors gives the exact circular inner product. -/
theorem inner_faceArcVector (hθ : K.faceAngle s u v ∈ Ioo 0 π) (t z : ℝ) :
    inner ℝ (evaluate (K.position s) (K.faceArcVector s u v t))
      (evaluate (K.position s) (K.faceArcVector s u v z)) = cos (t-z) := by
  let θ := K.faceAngle s u v
  let A := evaluate (K.position s)
  have hn : sin θ ≠ 0 := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  have uv : inner ℝ (A u) (A v) = cos θ := inner_eq_cos_angle_of_norm_eq_one hu.unit_norm hv.unit_norm
  have vu : inner ℝ (A v) (A u) = cos θ := (real_inner_comm _ _).trans uv
  have uu : inner ℝ (A u) (A u) = 1 := inner_self_eq_one_of_norm_eq_one hu.unit_norm
  have vv : inner ℝ (A v) (A v) = 1 := inner_self_eq_one_of_norm_eq_one hv.unit_norm
  change inner ℝ (A ((sin (θ-t)/sin θ) • u + (sin t/sin θ) • v))
    (A ((sin (θ-z)/sin θ) • u + (sin z/sin θ) • v)) = _
  simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, uu, vv, uv, vu, sin_sub, cos_sub, mul_one]
  field_simp [hn]
  ring_nf
  rw [sin_sq θ]
  ring

/-- All vectors on the arclength interval are actual inward unit directions of this face. -/
theorem faceArcVector_isFaceUnitDirection (hθ : K.faceAngle s u v ∈ Ioo 0 π)
    {t : ℝ} (ht : t ∈ Icc 0 (K.faceAngle s u v)) :
    K.IsFaceUnitDirection o s (K.faceArcVector s u v t) := by
  let θ := K.faceAngle s u v
  have pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have a : 0 ≤ sin (θ-t)/sin θ := div_nonneg
    (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr ht.2) (by linarith [ht.1, hθ.2] : θ-t ≤ π)) pos.le
  have b : 0 ≤ sin t/sin θ := div_nonneg (sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθ.2.le)) pos.le
  refine ⟨hu.center_mem, (directions s.val).add_mem ((directions s.val).smul_mem _ hu.tangent)
    ((directions s.val).smul_mem _ hv.tangent), fun i hi ↦ ?_, ?_⟩
  · exact add_nonneg (mul_nonneg a (hu.inward i hi)) (mul_nonneg b (hv.inward i hi))
  · have H := K.inner_faceArcVector hu hv hθ t t
    rw [real_inner_self_eq_norm_sq, sub_self, cos_zero] at H
    exact EVIPaper.Sec2.eq_of_sq_eq_sq (norm_nonneg _) zero_le_one (H.trans (one_pow 2).symm)

omit hu hv in
/-- Both endpoints of the minor arc in global barycentric coordinates. -/
theorem faceArcVector_ends (hθ : K.faceAngle s u v ∈ Ioo 0 π) :
    K.faceArcVector s u v 0 = u ∧ K.faceArcVector s u v (K.faceAngle s u v) = v := by
  have hn := (sin_pos_of_pos_of_lt_pi hθ.1 hθ.2).ne'
  simp [faceArcVector, hn]

/-- Every two points of the arc have face angle equal to their parameter difference. -/
theorem faceAngle_faceArcVector (hθ : K.faceAngle s u v ∈ Ioo 0 π) {t z : ℝ}
    (ht : t ∈ Icc 0 (K.faceAngle s u v)) (hz : z ∈ Icc 0 (K.faceAngle s u v)) :
    K.faceAngle s (K.faceArcVector s u v t) (K.faceArcVector s u v z) = |t-z| := by
  have htu := K.faceArcVector_isFaceUnitDirection hu hv hθ ht
  have hzu := K.faceArcVector_isFaceUnitDirection hu hv hθ hz
  have bound : |t-z| ≤ π := abs_le.mpr ⟨by linarith [ht.1,hz.2,hθ.2], by linarith [ht.2,hz.1,hθ.2]⟩
  unfold faceAngle angle
  rw [htu.unit_norm, hzu.unit_norm, one_mul, div_one, K.inner_faceArcVector hu hv hθ,
    ← cos_abs, arccos_cos (abs_nonneg _) bound]

/-- In a short arc's interior a zero center coordinate stays zero exactly when it
vanishes on both boundary directions. -/
theorem faceArcVector_zero_iff (hθ : K.faceAngle s u v ∈ Ioo 0 π)
    {t : ℝ} (ht : t ∈ Ioo 0 (K.faceAngle s u v)) {i : V} (hi : o.coord i = 0) :
    K.faceArcVector s u v t i = 0 ↔ u i = 0 ∧ v i = 0 := by
  let θ := K.faceAngle s u v
  have pos : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have a : 0 < sin (θ-t)/sin θ := div_pos
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr ht.2) (by linarith [ht.1,hθ.2] : θ-t < π)) pos
  have b : 0 < sin t/sin θ := div_pos (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans hθ.2)) pos
  change sin (θ-t)/sin θ*u i + sin t/sin θ*v i = 0 ↔ _
  rw [add_eq_zero_iff_of_nonneg (mul_nonneg a.le (hu.inward i hi)) (mul_nonneg b.le (hv.inward i hi))]
  simp only [mul_eq_zero, a.ne', b.ne', false_or]

/-- The parameter of a represented direction is recovered as its angle to the initial ray. -/
theorem faceAngle_faceArcVector_left (hθ : K.faceAngle s u v ∈ Ioo 0 π)
    {t : ℝ} (ht : t ∈ Icc 0 (K.faceAngle s u v)) :
    K.faceAngle s u (K.faceArcVector s u v t) = t := by
  have H := K.faceAngle_faceArcVector hu hv hθ (t := 0) ⟨le_rfl, hθ.1.le⟩ ht
  rwa [(K.faceArcVector_ends hθ).1, zero_sub, abs_neg, abs_of_nonneg ht.1] at H

/-- The parametrization is injective up to and including both endpoints. -/
theorem faceArcVector_injOn (hθ : K.faceAngle s u v ∈ Ioo 0 π) :
    InjOn (K.faceArcVector s u v) (Icc 0 (K.faceAngle s u v)) := by
  intro t ht z hz eq
  rw [← K.faceAngle_faceArcVector_left hu hv hθ ht, eq,
    K.faceAngle_faceArcVector_left hu hv hθ hz]

/-- Every inward unit direction in the positive span of the endpoints occurs on the arc,
at its Euclidean angle from the initial endpoint. -/
theorem faceArcVector_eq_of_nonneg_combination {w : V → ℝ} (hw : K.IsFaceUnitDirection o s w)
    (hθ : K.faceAngle s u v ∈ Ioo 0 π) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hwrep : w = a • u + b • v) :
    K.faceAngle s u w ∈ Icc 0 (K.faceAngle s u v) ∧
      K.faceArcVector s u v (K.faceAngle s u w) = w := by
  let A := evaluate (K.position s)
  let t := K.faceAngle s u w
  let θ := K.faceAngle s u v
  have W : A w = a • A u + b • A v := by rw [hwrep, map_add, map_smul, map_smul]
  have span : A w ∈ Submodule.span ℝ≥0 {A u, A v} :=
    Submodule.mem_span_pair.mpr ⟨⟨a,ha⟩, ⟨b,hb⟩, W.symm⟩
  have hn : A w ≠ 0 := norm_ne_zero_iff.mp (hw.unit_norm.trans_ne one_ne_zero)
  have total : θ = t + K.faceAngle s w v := angle_eq_angle_add_add_angle_add_of_mem_span hn span
  have tailNonneg : 0 ≤ K.faceAngle s w v := angle_nonneg _ _
  have ht : t ∈ Icc 0 θ := ⟨angle_nonneg _ _, (le_add_of_nonneg_right tailNonneg).trans_eq total.symm⟩
  let p := K.faceArcVector s u v t
  have hp : K.IsFaceUnitDirection o s p := K.faceArcVector_isFaceUnitDirection hu hv hθ ht
  have left : K.faceAngle s u p = K.faceAngle s u w := K.faceAngle_faceArcVector_left hu hv hθ ht
  have right : K.faceAngle s p v = K.faceAngle s w v := by
    have H := K.faceAngle_faceArcVector hu hv hθ ht (z := θ) ⟨hθ.1.le, le_rfl⟩
    rw [(K.faceArcVector_ends hθ).2, abs_of_nonpos (sub_nonpos.mpr ht.2)] at H
    change K.faceAngle s p v = -(t-θ) at H
    linarith only [H,total]
  have UL : inner ℝ (A u) (A p) = inner ℝ (A u) (A w) := calc
    _ = cos (K.faceAngle s u p) := inner_eq_cos_angle_of_norm_eq_one hu.unit_norm hp.unit_norm
    _ = _ := (congrArg cos left).trans (inner_eq_cos_angle_of_norm_eq_one hu.unit_norm hw.unit_norm).symm
  have VR : inner ℝ (A p) (A v) = inner ℝ (A w) (A v) := calc
    _ = cos (K.faceAngle s p v) := inner_eq_cos_angle_of_norm_eq_one hp.unit_norm hv.unit_norm
    _ = _ := (congrArg cos right).trans (inner_eq_cos_angle_of_norm_eq_one hw.unit_norm hv.unit_norm).symm
  have VL : inner ℝ (A v) (A p) = inner ℝ (A v) (A w) :=
    (real_inner_comm _ _).trans (VR.trans (real_inner_comm _ _))
  have eqinner (n : EuclideanSpace ℝ (Fin 2)) : inner ℝ (A w) n =
      a * inner ℝ (A u) n + b * inner ℝ (A v) n := by
    rw [W, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have same : inner ℝ (A w) (A p) = 1 := by
    rw [eqinner, UL, VL, ← eqinner]
    exact inner_self_eq_one_of_norm_eq_one hw.unit_norm
  exact ⟨ht, K.eq_of_tangent_evaluate_eq s hp.tangent hw.tangent
    ((inner_eq_one_iff_of_norm_eq_one hw.unit_norm hp.unit_norm).mp same).symm⟩

omit hu hv

variable {u₀ : K.UnitDirection o}

/-- The face arc in the common angular component of its endpoint directions. -/
noncomputable def componentFaceArc (x y : K.AngularComponent u₀)
    (hx : K.IsFaceUnitDirection o s x.direction.val) (hy : K.IsFaceUnitDirection o s y.direction.val)
    (hθ : K.faceAngle s x.direction.val y.direction.val ∈ Ioo 0 π)
    (t : Icc 0 (K.faceAngle s x.direction.val y.direction.val)) : K.AngularComponent u₀ :=
  let ht := K.faceArcVector_isFaceUnitDirection hx hy hθ t.property
  let w : K.UnitDirection o := ⟨_, s, ht⟩
  let short : K.faceAngle s x.direction.val w.val < π :=
    (K.faceAngle_faceArcVector_left hx hy hθ t.property).trans_lt (t.property.2.trans_lt hθ.2)
  ⟨w, .trans _ _ _ x.connected (.rel _ _ ⟨s,hx,ht,short⟩)⟩

/-- A face arc has speed at most one in the whole component, even if another face
offers a shorter route between some of its points. -/
theorem componentFaceArc_dist_le (x y : K.AngularComponent u₀)
    (hx : K.IsFaceUnitDirection o s x.direction.val) (hy : K.IsFaceUnitDirection o s y.direction.val)
    (hθ : K.faceAngle s x.direction.val y.direction.val ∈ Ioo 0 π)
    (t z : Icc 0 (K.faceAngle s x.direction.val y.direction.val)) :
    dist (K.componentFaceArc x y hx hy hθ t) (K.componentFaceArc x y hx hy hθ z) ≤ |(t:ℝ)-z| := by
  let p := K.componentFaceArc x y hx hy hθ t
  let q := K.componentFaceArc x y hx hy hθ z
  have H : K.faceAngle s p.direction.val q.direction.val = |(t:ℝ)-z| :=
    K.faceAngle_faceArcVector hx hy hθ t.property z.property
  have bound : |(t:ℝ)-z| < π := abs_lt.mpr
    ⟨by linarith [t.property.1, z.property.2, hθ.2], by linarith [t.property.2, z.property.1, hθ.2]⟩
  exact (K.componentDist_le_arcString (x := p) (y := q) (AngularArcString.single K s
    (K.faceArcVector_isFaceUnitDirection hx hy hθ t.property)
    (K.faceArcVector_isFaceUnitDirection hx hy hθ z.property) (H.trans_lt bound))).trans_eq H

end CurvatureSign.FiniteEuclideanComplex

