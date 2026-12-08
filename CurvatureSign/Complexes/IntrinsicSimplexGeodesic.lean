module

public import CurvatureSign.Complexes.IntrinsicSimplexMetric
public import CurvatureSign.GraphCones.EquilateralRealization
public import EVIPaper.Found.G.GeodesicCriterion
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Attainment of the intrinsic distance on a finite Euclidean complex

Straight segments parametrize the face strings. Compactness gives a limiting
path whose speed bound is the endpoint distance.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real EVIPaper.Sec2
open scoped NNReal

/-- On a compact metric space the possible speed bounds for paths with fixed
endpoints form a closed set. An approximation to the endpoint distance from
above therefore gives a constant-speed geodesic. -/
theorem geodesic_of_approximate_lipschitz_paths {X : Type*} [MetricSpace X] [CompactSpace X]
    (x y : X) (approx : ∀ L : ℝ, dist x y < L → ∃ f : unitInterval → X,
      f 0 = x ∧ f 1 = y ∧ ∀ s t, dist (f s) (f t) ≤ dist s t*L) :
    ∃ γ : ℝ → X, IsGeodesicBetween γ x y := by
  let A : Set (ℝ × (unitInterval → X)) := {p | p.2 0 = x ∧ p.2 1 = y ∧
    ∀ s t, dist (p.2 s) (p.2 t) ≤ dist s t*p.1}
  have ev (t : unitInterval) : Continuous (fun p : ℝ × (unitInterval → X) ↦ p.2 t) :=
    (continuous_apply t).comp continuous_snd
  have closed : IsClosed A := by
    change IsClosed ({p : ℝ × (unitInterval → X) | p.2 0 = x} ∩
      ({p | p.2 1 = y} ∩ {p | ∀ s t, dist (p.2 s) (p.2 t) ≤ dist s t*p.1}))
    simp only [ofPred_forall]
    exact (isClosed_eq (ev 0) continuous_const).inter ((isClosed_eq (ev 1) continuous_const).inter
      (isClosed_iInter fun s ↦ isClosed_iInter fun t ↦
        isClosed_le ((ev s).dist (ev t)) (continuous_const.mul continuous_fst)))
  have inc : Ioi (dist x y) ⊆ Prod.fst '' A := by
    intro L hL
    obtain ⟨f,hf⟩ := approx L hL
    exact ⟨(L,f),hf,rfl⟩
  have limit : dist x y ∈ closure (Ioi (dist x y)) := by rw [closure_Ioi]; exact le_rfl
  obtain ⟨⟨L,f⟩,hf,eq⟩ := closure_minimal inc (isClosedMap_fst_of_compactSpace A closed) limit
  change L = dist x y at eq
  subst L
  have f₀ : f 0 = x := hf.1
  have f₁ : f 1 = y := hf.2.1
  have h₀ : projIcc 0 1 zero_le_one (0:ℝ) = 0 := projIcc_of_mem zero_le_one zero_mem_unit
  have h₁ : projIcc 0 1 zero_le_one (1:ℝ) = 1 := projIcc_of_mem zero_le_one one_mem_unit
  refine ⟨fun t ↦ f (projIcc 0 1 zero_le_one t),IsGeodesic.of_dist_le ?_,(congrArg f h₀).trans f₀,
    (congrArg f h₁).trans f₁⟩
  intro s hs t ht
  simp only [h₀,h₁,f₀,f₁,projIcc_of_mem zero_le_one hs,projIcc_of_mem zero_le_one ht]
  simpa only [Subtype.dist_eq,Real.dist_eq,abs_sub_comm s t] using
    hf.2.2 (⟨s,hs⟩ : unitInterval) (⟨t,ht⟩ : unitInterval)

namespace FiniteEuclideanComplex

open EuclideanFace

variable {V : Type*} [Fintype V] (K : FiniteEuclideanComplex V)

/-- The straight segment in the chosen simplex, using barycentric interpolation. -/
noncomputable def faceSegment (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) (t : unitInterval) : K.Point :=
  K.facePoint s ⟨AffineMap.lineMap x.coord y.coord (t:ℝ),by
    rw [AffineMap.lineMap_apply_module]
    exact convex_weights s.val hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)⟩

@[simp] theorem faceSegment_zero (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) : K.faceSegment s hx hy 0 = x := by
  apply Point.ext
  exact AffineMap.lineMap_apply_zero _ _

@[simp] theorem faceSegment_one (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) : K.faceSegment s hx hy 1 = y := by
  apply Point.ext
  exact AffineMap.lineMap_apply_one _ _

/-- The intrinsic speed of a straight segment is bounded by its Euclidean face length. -/
theorem dist_faceSegment_le (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) (u v : unitInterval) :
    dist (K.faceSegment s hx hy u) (K.faceSegment s hx hy v) ≤ dist u v*K.faceLength s x y := by
  have mem (t : unitInterval) : (K.faceSegment s hx hy t).coord ∈ weights s.val := by
    change AffineMap.lineMap x.coord y.coord (t:ℝ) ∈ weights s.val
    rw [AffineMap.lineMap_apply_module]
    exact convex_weights s.val hx hy (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  apply (K.dist_le_faceLength s (mem u) (mem v)).trans_eq
  let A := evaluate (K.position s)
  have lin (t : unitInterval) : A (K.faceSegment s hx hy t).coord =
      AffineMap.lineMap (A x.coord) (A y.coord) (t:ℝ) := by
    change A (AffineMap.lineMap x.coord y.coord (t:ℝ)) = _
    simp [AffineMap.lineMap_apply_module]
  change dist (A _) (A _) = dist u v*dist (A x.coord) (A y.coord)
  rw [lin u,lin v]
  exact dist_lineMap_lineMap _ _ (u:ℝ) (v:ℝ)

private theorem face_unit_speed (s : K.Face) {x y : K.Point}
    (hx : x.coord ∈ weights s.val) (hy : y.coord ∈ weights s.val) :
    ∃ f : ℝ → K.Point, f 0 = x ∧ f (K.faceLength s x y) = y ∧
      LipschitzOnWith 1 f (Icc 0 (K.faceLength s x y)) := by
  let d := K.faceLength s x y
  have hnon : 0 ≤ d := dist_nonneg
  rcases hnon.eq_or_lt with hz | hd
  · have hxy : x = y := dist_le_zero.mp ((K.dist_le_faceLength s hx hy).trans_eq hz.symm)
    exact ⟨fun _ ↦ x,rfl,hxy,(LipschitzWith.const' (K := 1) x).lipschitzOnWith⟩
  let f (t : ℝ) := K.faceSegment s hx hy (projIcc 0 1 zero_le_one (t/d))
  have mem {t : ℝ} (ht : t ∈ Icc 0 d) : t/d ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg ht.1 hd.le,(div_le_one hd).mpr ht.2⟩
  refine ⟨f,by simp [f],?_,lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_⟩
  · change K.faceSegment s hx hy (projIcc 0 1 zero_le_one (d/d)) = y
    simp [hd.ne']
  · change dist (K.faceSegment s hx hy (projIcc 0 1 zero_le_one (a/d)))
        (K.faceSegment s hx hy (projIcc 0 1 zero_le_one (b/d))) ≤ (1:ℝ≥0)*dist a b
    rw [projIcc_of_mem zero_le_one (mem ha),projIcc_of_mem zero_le_one (mem hb)]
    have H := K.dist_faceSegment_le s hx hy ⟨a/d,mem ha⟩ ⟨b/d,mem hb⟩
    change _ ≤ dist (⟨a/d,mem ha⟩ : unitInterval) ⟨b/d,mem hb⟩*d at H
    simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq,← sub_div,abs_div,
      abs_of_pos hd,div_mul_cancel₀ _ hd.ne'] using H

/-- A face string of Euclidean length l interpolates to a path of speed at most
one on [0,l], including strings with constant edges. -/
theorem FaceString.exists_lipschitz_path {x y : K.Point} {l : ℝ} (h : K.FaceString x y l) :
    ∃ f : ℝ → K.Point, f 0 = x ∧ f l = y ∧ LipschitzOnWith 1 f (Icc 0 l) := by
  induction h with
  | nil p => exact ⟨fun _ ↦ p,rfl,rfl,(LipschitzWith.const' (K := 1) p).lipschitzOnWith⟩
  | @cons p q z l s hp hq tail ih =>
    obtain ⟨f,h₀,h₁,hf⟩ := face_unit_speed K s hp hq
    obtain ⟨g,g₀,g₁,hg⟩ := ih
    obtain ⟨w,w₀,w₁,hw⟩ := join_lipschitz_intervals dist_nonneg tail.length_nonneg
      (h₁.trans g₀.symm) hf hg
    exact ⟨w,w₀.trans h₀,w₁.trans g₁,hw⟩

/-- Every pair in the intrinsic metric is joined by a constant-speed geodesic. -/
theorem geodesicRealization : GeodesicSpace K.Point where
  exists_geodesic x y := by
    apply geodesic_of_approximate_lipschitz_paths
    intro L hL
    obtain ⟨l,h,hl⟩ := K.exists_faceString_lt hL
    obtain ⟨f,h₀,h₁,hf⟩ := h.exists_lipschitz_path K
    have mem (t : unitInterval) : (t:ℝ)*l ∈ Icc 0 l := ⟨mul_nonneg t.property.1 h.length_nonneg,
      (mul_le_mul_of_nonneg_right t.property.2 h.length_nonneg).trans_eq (one_mul _)⟩
    refine ⟨fun t ↦ f ((t:ℝ)*l),?_,?_,fun s t ↦ ?_⟩
    · change f (0*l) = x
      rwa [zero_mul]
    · change f (1*l) = y
      rwa [one_mul]
    · have H := hf.dist_le_mul _ (mem s) _ (mem t)
      calc
        _ ≤ dist s t*l := by
          simpa only [NNReal.coe_one,one_mul,Subtype.dist_eq,Real.dist_eq,← sub_mul,abs_mul,
            abs_of_nonneg h.length_nonneg] using H
        _ ≤ _ := mul_le_mul_of_nonneg_left hl.le dist_nonneg

end FiniteEuclideanComplex

end CurvatureSign
