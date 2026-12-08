module

public import CurvatureSign.GraphCones.EquilateralRealization
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Joining a finite family of pointed metric graphs at a vertex

The axes in the finite ℓ¹ product identify all the distinguished points. This
gives the exact metric along each branch and between different branches.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper.Sec2
open scoped BigOperators

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Y : ι → Type*} [∀ i, MetricSpace (Y i)]

/-- An isometric embedding preserves the length and arclength parametrization of an edge. -/
noncomputable def LinkEdge.mapIsometry {A B : Type*} [MetricSpace A] [MetricSpace B]
    (E : LinkEdge A) {f : A → B} (hf : Isometry f) : LinkEdge B where
  length := E.length
  positive := E.positive
  arc := f ∘ E.arc
  arclength s hs t ht := (hf.dist_eq _ _).trans (E.arclength s hs t ht)

/-- The union of the axes through the chosen basepoint in the finite ℓ¹ product. -/
def GraphBouquet (a : ∀ i, Y i) : Set (PiLp 1 Y) :=
  {u | u = WithLp.toLp 1 a ∨ ∃ (i : ι) (x : Y i), u = WithLp.toLp 1 (Function.update a i x)}

namespace GraphBouquet

variable (a : ∀ i, Y i)

noncomputable def center : GraphBouquet a := ⟨WithLp.toLp 1 a,Or.inl rfl⟩

noncomputable def branch (i : ι) (x : Y i) : GraphBouquet a :=
  ⟨WithLp.toLp 1 (Function.update a i x),Or.inr ⟨i,x,rfl⟩⟩

omit [Fintype ι] [∀ i, MetricSpace (Y i)] in
@[simp] theorem branch_base (i : ι) : branch a i (a i) = center a := by
  apply Subtype.ext
  simp [branch,center,Function.update_eq_self]

omit [Fintype ι] [∀ i, MetricSpace (Y i)] in
theorem exists_branch [Nonempty ι] (z : GraphBouquet a) : ∃ i x, z = branch a i x := by
  rcases z.property with h | ⟨i,x,h⟩
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i,a i,(Subtype.ext h : z = center a).trans (branch_base a i).symm⟩
  · exact ⟨i,x,Subtype.ext h⟩

omit [DecidableEq ι] in
private theorem dist_product (x y : PiLp 1 Y) : dist x y = ∑ i, dist (x i) (y i) := by
  simpa only [ENNReal.toReal_one,Real.rpow_one,div_one] using
    (PiLp.dist_eq_sum (p := 1) (by simp) x y)

@[simp] theorem dist_branch_same (i : ι) (x y : Y i) :
    dist (branch a i x) (branch a i y) = dist x y := by
  rw [Subtype.dist_eq,dist_product]
  change (∑ k, dist (Function.update a i x k) (Function.update a i y k)) = _
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Function.update_of_ne hj]
  · simp

theorem isometry_branch (i : ι) : Isometry (branch a i) :=
  Isometry.of_dist_eq (dist_branch_same a i)

/-- Distances between two different axes add their distances to the center. -/
theorem dist_branch_other {i j : ι} (h : i ≠ j) (x : Y i) (y : Y j) :
    dist (branch a i x) (branch a j y) = dist x (a i) + dist (a j) y := by
  rw [Subtype.dist_eq,dist_product]
  change (∑ k, dist (Function.update a i x k) (Function.update a j y k)) = _
  calc
    _ = ∑ k, ((if k = i then dist x (a i) else 0) + (if k = j then dist (a j) y else 0)) := by
      apply Finset.sum_congr rfl
      intro k _
      rcases eq_or_ne k i with rfl | hi
      · simp [h]
      rcases eq_or_ne k j with rfl | hj
      · simp [hi]
      · simp [hi,hj]
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Shortest paths within each branch remain shortest. For different branches
the two geodesics to the center concatenate with exactly additive lengths. -/
theorem geodesic [Nonempty ι] (g : ∀ i, GeodesicSpace (Y i)) : GeodesicSpace (GraphBouquet a) := by
  have within (i : ι) (x y : Y i) : ∃ γ, IsGeodesicBetween γ (branch a i x) (branch a i y) := by
    obtain ⟨γ,hγ,hs,ht⟩ := (g i).exists_geodesic x y
    refine ⟨fun t ↦ branch a i (γ t),⟨fun s hs t ht ↦ ?_⟩,congrArg (branch a i) hs,congrArg (branch a i) ht⟩
    simpa only [dist_branch_same] using hγ.dist_eq s hs t ht
  constructor
  intro v w
  obtain ⟨i,x,rfl⟩ := exists_branch a v
  obtain ⟨j,y,rfl⟩ := exists_branch a w
  rcases eq_or_ne i j with rfl | hij
  · exact within i x y
  obtain ⟨α,hα⟩ := within i x (a i)
  obtain ⟨β,hβ⟩ := within j (a j) y
  rw [branch_base] at hα hβ
  refine exists_geodesic_join_of_dist_add hα hβ ?_
  rw [dist_branch_other a hij]
  congr 1
  · rw [← branch_base a i,dist_branch_same]
  · rw [← branch_base a j,dist_branch_same]

private theorem eq_base_of_branch_eq {i j : ι} (h : i ≠ j) {x : Y i} {y : Y j}
    (eq : branch a i x = branch a j y) : x = a i := by
  have H := dist_branch_other a h x y
  rw [eq,dist_self] at H
  exact dist_eq_zero.mp (by linarith only [H,dist_nonneg (x := x) (y := a i),dist_nonneg (x := a j) (y := y)])

/-- Identifying a distinguished vertex of each of finitely many metric graphs
gives another finite metric graph. All original edges retain their arclengths. -/
noncomputable def finiteMetricLink [Nonempty ι] (G : ∀ i, FiniteMetricLink (Y i))
    (baseVertex : ∀ i, a i ∈ (G i).vertices) : FiniteMetricLink (GraphBouquet a) where
  Edge := Σ i, (G i).Edge
  finite := by
    let : ∀ i, Finite (G i).Edge := fun i ↦ (G i).finite
    infer_instance
  edge e := ((G e.1).edge e.2).mapIsometry (isometry_branch a e.1)
  vertices := ⋃ i, branch a i '' (G i).vertices
  vertices_finite := finite_iUnion fun i ↦ (G i).vertices_finite.image _
  ends := by
    rintro ⟨i,e⟩
    exact ⟨mem_iUnion.mpr ⟨i,_,((G i).ends e).1,rfl⟩,mem_iUnion.mpr ⟨i,_,((G i).ends e).2,rfl⟩⟩
  cover := by
    intro z
    obtain ⟨i,x,rfl⟩ := exists_branch a z
    rcases (G i).cover x with hx | ⟨e,t,ht,rfl⟩
    · exact Or.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)
    · exact Or.inr ⟨⟨i,e⟩,t,ht,rfl⟩
  no_vertex := by
    rintro ⟨i,e⟩
    apply disjoint_left.mpr
    rintro z hz ⟨t,ht,rfl⟩
    obtain ⟨j,y,hy,eq⟩ := mem_iUnion.mp hz
    change branch a j y = branch a i (((G i).edge e).arc t) at eq
    rcases eq_or_ne i j with rfl | hij
    · have h := (isometry_branch a i).injective eq
      exact disjoint_left.mp ((G i).no_vertex e) (h ▸ hy) ⟨t,ht,rfl⟩
    · have h := eq_base_of_branch_eq a hij eq.symm
      exact disjoint_left.mp ((G i).no_vertex e) (baseVertex i) ⟨t,ht,h⟩
  disjoint := by
    rintro ⟨i,e⟩ ⟨j,f⟩ hef
    apply disjoint_left.mpr
    rintro z ⟨t,ht,rfl⟩ ⟨u,hu,eq⟩
    change branch a j (((G j).edge f).arc u) = branch a i (((G i).edge e).arc t) at eq
    rcases eq_or_ne i j with rfl | hij
    · have h := (isometry_branch a i).injective eq
      exact disjoint_left.mp ((G i).disjoint e f (fun he ↦ hef (he ▸ rfl))) ⟨t,ht,rfl⟩ ⟨u,hu,h⟩
    · have h := eq_base_of_branch_eq a hij eq.symm
      exact disjoint_left.mp ((G i).no_vertex e) (baseVertex i) ⟨t,ht,h⟩
  geodesic := geodesic a fun i ↦ (G i).geodesic

end GraphBouquet
end CurvatureSign.GraphCone
