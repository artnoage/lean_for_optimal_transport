module

public import CurvatureSign.Complexes.GraphBouquet
public import EVIPaper.Found.G.Planar

/-!
# Attaching an interval of length π to a vertex of a finite metric graph

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper.Sec2 EVIPaper.Sec3

universe u

/-- An interval that can be used as a branch of a graph in any universe. -/
abbrev LinkInterval := ULift.{u} (Icc (0:ℝ) π)

namespace LinkInterval

noncomputable def point (t : ℝ) : LinkInterval.{u} := ⟨projIcc 0 π pi_pos.le t⟩

theorem coord_point {t : ℝ} (ht : t ∈ Icc (0:ℝ) π) : (point.{u} t).down.val = t :=
  congrArg Subtype.val (projIcc_of_mem pi_pos.le ht)

theorem point_coord (v : LinkInterval.{u}) : point v.down.val = v := by
  apply ULift.ext
  exact Subtype.ext (coord_point v.down.property)

theorem dist_point {s t : ℝ} (hs : s ∈ Icc (0:ℝ) π) (ht : t ∈ Icc (0:ℝ) π) :
    dist (point.{u} s) (point t) = |s-t| := by
  change |(point s : LinkInterval.{u}).down.val - (point t : LinkInterval.{u}).down.val| = _
  rw [coord_point hs,coord_point ht]

noncomputable def edge : LinkEdge LinkInterval.{u} :=
  ⟨π,pi_pos,point,fun _ hs _ ht ↦ dist_point hs ht⟩

theorem geodesic : GeodesicSpace LinkInterval.{u} := by
  constructor
  intro x y
  let f (t : ℝ) := seg x.down.val y.down.val t
  have inside {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : f t ∈ Icc (0:ℝ) π :=
    (convex_Icc 0 π) x.down.property y.down.property (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have f0 : f 0 = x.down.val := seg_zero _ _
  have f1 : f 1 = y.down.val := seg_one _ _
  refine ⟨fun t ↦ point (f t),⟨fun s hs t ht ↦ ?_⟩,(congrArg point f0).trans (point_coord x),(congrArg point f1).trans (point_coord y)⟩
  rw [dist_point (inside hs) (inside ht),dist_point (inside zero_mem_unit) (inside one_mem_unit)]
  exact (isGeodesic_seg x.down.val y.down.val).dist_eq s hs t ht

/-- One arclength edge presents the interval as a finite metric graph. -/
noncomputable def finiteMetricLink : FiniteMetricLink LinkInterval.{u} where
  Edge := Unit
  finite := inferInstance
  edge _ := edge
  vertices := {point 0,point π}
  vertices_finite := (finite_singleton _).insert _
  ends _ := ⟨by simp [edge],by simp [edge]⟩
  cover z := by
    rcases z.down.property.1.eq_or_lt with h | h
    · left
      apply mem_insert_iff.mpr (Or.inl ?_)
      exact (point_coord z).symm.trans (congrArg point h.symm)
    rcases z.down.property.2.eq_or_lt with k | k
    · left
      apply mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr ?_))
      exact (point_coord z).symm.trans (congrArg point k)
    · exact Or.inr ⟨(),z.down.val,⟨h,k⟩,point_coord z⟩
  no_vertex _ := by
    apply disjoint_left.mpr
    rintro z hz ⟨t,ht,rfl⟩
    rcases mem_insert_iff.mp hz with h | h
    · have eq := congrArg (fun x : LinkInterval.{u} ↦ x.down.val) h
      change (point.{u} t).down.val = (point.{u} 0).down.val at eq
      rw [coord_point (Ioo_subset_Icc_self ht),coord_point ⟨le_rfl,pi_pos.le⟩] at eq
      exact ht.1.ne' eq
    · have eq := congrArg (fun x : LinkInterval.{u} ↦ x.down.val) (mem_singleton_iff.mp h)
      change (point.{u} t).down.val = (point.{u} π).down.val at eq
      rw [coord_point (Ioo_subset_Icc_self ht),coord_point ⟨pi_pos.le,le_rfl⟩] at eq
      exact ht.2.ne eq
  disjoint i j h := (h (Subsingleton.elim i j)).elim
  geodesic := geodesic

theorem zero_vertex : point.{u} 0 ∈ finiteMetricLink.vertices := by
  change _ ∈ ({point 0,point π} : Set LinkInterval)
  simp

theorem pi_vertex : point.{u} π ∈ finiteMetricLink.vertices := by
  change _ ∈ ({point 0,point π} : Set LinkInterval)
  simp

end LinkInterval

/-- The two branches used to attach a stem at a chosen point of a metric space. -/
def StemBranch (Y : Type u) : Bool → Type u
  | false => Y
  | true => LinkInterval.{u}

namespace StemBranch

variable {Y : Type u} [MetricSpace Y]

noncomputable instance metric (i : Bool) : MetricSpace (StemBranch Y i) := by
  cases i
  · exact ‹MetricSpace Y›
  · exact inferInstanceAs (MetricSpace LinkInterval.{u})

noncomputable def root (a : Y) : ∀ i, StemBranch Y i
  | false => a
  | true => LinkInterval.point π

noncomputable def graph (G : FiniteMetricLink Y) : ∀ i, FiniteMetricLink (StemBranch Y i)
  | false => G
  | true => LinkInterval.finiteMetricLink

end StemBranch

/-- A graph with one closed stem attached at the distinguished vertex. -/
abbrev GraphWithStem {Y : Type u} [MetricSpace Y] (a : Y) := GraphBouquet (StemBranch.root a)

namespace GraphWithStem

variable {Y : Type u} [MetricSpace Y] (a : Y)

noncomputable def endPoint : GraphWithStem a :=
  GraphBouquet.branch (StemBranch.root a) true (LinkInterval.point 0)

noncomputable def embed (x : Y) : GraphWithStem a := GraphBouquet.branch (StemBranch.root a) false x

theorem isometry_embed : Isometry (embed a) := GraphBouquet.isometry_branch (StemBranch.root a) false

/-- Each original point is separated from the free end by the full stem length. -/
theorem dist_endPoint (x : Y) : dist (embed a x) (endPoint a) = dist x a + π := by
  have H := GraphBouquet.dist_branch_other (StemBranch.root a) (i := false) (j := true) (by decide)
    x (LinkInterval.point 0)
  change dist (embed a x) (endPoint a) = dist x a + dist (LinkInterval.point.{u} π) (LinkInterval.point 0) at H
  simpa only [LinkInterval.dist_point ⟨pi_pos.le,le_rfl⟩ ⟨le_rfl,pi_pos.le⟩,sub_zero,abs_of_nonneg pi_pos.le] using H

noncomputable def finiteMetricLink (G : FiniteMetricLink Y) (ha : a ∈ G.vertices) :
    FiniteMetricLink (GraphWithStem a) :=
  GraphBouquet.finiteMetricLink (StemBranch.root a) (StemBranch.graph G) (by
    intro i
    cases i
    · exact ha
    · exact LinkInterval.pi_vertex)

/-- The free end of the new stem is a vertex of the enlarged graph. -/
theorem endPoint_vertex (G : FiniteMetricLink Y) (ha : a ∈ G.vertices) :
    endPoint a ∈ (finiteMetricLink a G ha).vertices := by
  exact mem_iUnion.mpr ⟨true,LinkInterval.point 0,LinkInterval.zero_vertex,rfl⟩

end GraphWithStem

end CurvatureSign.GraphCone
