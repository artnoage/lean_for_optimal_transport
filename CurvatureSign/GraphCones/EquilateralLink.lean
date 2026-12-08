module

public import CurvatureSign.GraphCones.FiniteLink

/-!
# Path distances in complete equilateral multigraphs

Vertices and edge interiors form the points of the realization. Distances are
computed by moving directly on one edge or through its endpoints. Every value in
this formula is realized by a finite walk. Conversely, distance from a fixed point
increases by at most arclength along every edge, so no shorter walk is possible.
Parallel edges are distinct.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set

/-- Every pair of different vertices has an edge. Multiple edges are permitted. -/
structure EquilateralGraph where
  Vertex : Type
  Edge : Type
  vertices_finite : Finite Vertex
  edges_finite : Finite Edge
  length : ℝ
  positive : 0 < length
  left : Edge → Vertex
  right : Edge → Vertex
  distinct : ∀ i, left i ≠ right i
  adjacent : ∀ u v : Vertex, u ≠ v → ∃ i,
    (left i = u ∧ right i = v) ∨ (left i = v ∧ right i = u)

namespace EquilateralGraph

variable (G : EquilateralGraph)

inductive Point
  | vertex (v : G.Vertex)
  | inside (e : G.Edge) (t : Ioo (0 : ℝ) G.length)

noncomputable def site (e : G.Edge) (t : ℝ) : G.Point :=
  if h₀ : t ≤ 0 then .vertex (G.left e)
  else if h₁ : G.length ≤ t then .vertex (G.right e)
  else .inside e ⟨t, lt_of_not_ge h₀, lt_of_not_ge h₁⟩

@[simp] theorem site_zero (e : G.Edge) : G.site e 0 = .vertex (G.left e) := by simp [site]

@[simp] theorem site_end (e : G.Edge) : G.site e G.length = .vertex (G.right e) := by
  simp [site, G.positive.not_ge]

@[simp] theorem site_inside (e : G.Edge) (t : Ioo (0 : ℝ) G.length) : G.site e t = .inside e t := by
  simp [site, t.property.1.not_ge, t.property.2.not_ge]

open Classical in
noncomputable def vertexCost (u v : G.Vertex) : ℝ := if u = v then 0 else G.length

@[simp] theorem vertexCost_self (v : G.Vertex) : G.vertexCost v v = 0 := by simp [vertexCost]

theorem vertexCost_nonneg (u v : G.Vertex) : 0 ≤ G.vertexCost u v := by
  unfold vertexCost
  split <;> first | exact le_rfl | exact G.positive.le

theorem vertexCost_comm (u v : G.Vertex) : G.vertexCost u v = G.vertexCost v u := by
  by_cases he : u = v
  · subst v
    rfl
  · simp [vertexCost, he, Ne.symm he]

theorem vertexCost_triangle (u v w : G.Vertex) :
    G.vertexCost u w ≤ G.vertexCost u v + G.vertexCost v w := by
  by_cases hu : u = v
  · subst v
    simp
  by_cases hv : v = w
  · subst w
    simp
  simp only [vertexCost, ite_eq_right hu, ite_eq_right hv]
  split <;> linarith only [G.positive]

def viaEnds (t a b : ℝ) : ℝ := min (t + a) (G.length - t + b)

noncomputable def toVertex (v : G.Vertex) : G.Point → ℝ
  | .vertex u => G.vertexCost v u
  | .inside i t => G.viaEnds t (G.vertexCost v (G.left i)) (G.vertexCost v (G.right i))

theorem toVertex_nonneg (v : G.Vertex) (p : G.Point) : 0 ≤ G.toVertex v p := by
  cases p with
  | vertex u => exact G.vertexCost_nonneg _ _
  | inside i t =>
    exact le_min (add_nonneg t.property.1.le (G.vertexCost_nonneg _ _))
      (add_nonneg (sub_nonneg.mpr t.property.2.le) (G.vertexCost_nonneg _ _))

theorem toVertex_change (v u : G.Vertex) (p : G.Point) :
    G.toVertex v p ≤ G.vertexCost v u + G.toVertex u p := by
  cases p with
  | vertex w => exact G.vertexCost_triangle _ _ _
  | inside i t =>
    simp only [toVertex, viaEnds, add_min]
    exact min_le_min (by linarith only [G.vertexCost_triangle v u (G.left i)])
      (by linarith only [G.vertexCost_triangle v u (G.right i)])

theorem ends_cost (i : G.Edge) : G.vertexCost (G.left i) (G.right i) = G.length := by
  simp [vertexCost, G.distinct]

@[simp] theorem toVertex_left (i : G.Edge) (t : Ioo (0 : ℝ) G.length) :
    G.toVertex (G.left i) (.inside i t) = t := by
  simp only [toVertex, viaEnds, vertexCost_self, G.ends_cost, add_zero]
  exact min_eq_left (by linarith only [t.property.2])

@[simp] theorem toVertex_right (i : G.Edge) (t : Ioo (0 : ℝ) G.length) :
    G.toVertex (G.right i) (.inside i t) = G.length - t := by
  rw [toVertex, viaEnds, G.vertexCost_comm (G.right i), G.ends_cost, G.vertexCost_self, add_zero]
  exact min_eq_right (by linarith only [t.property.1])

open Classical in
noncomputable def pageCost (p : G.Point) (e : G.Edge) (t : ℝ) : ℝ :=
  match p with
  | .vertex v => G.viaEnds t (G.vertexCost (G.left e) v) (G.vertexCost (G.right e) v)
  | .inside i s => if e = i then |t - s|
    else G.viaEnds t (G.toVertex (G.left e) p) (G.toVertex (G.right e) p)

noncomputable def routeLength (p : G.Point) : G.Point → ℝ
  | .vertex v => G.toVertex v p
  | .inside e t => G.pageCost p e t

theorem viaEnds_at_vertices (e : G.Edge) (p : G.Point) :
    G.viaEnds 0 (G.toVertex (G.left e) p) (G.toVertex (G.right e) p) = G.toVertex (G.left e) p ∧
    G.viaEnds G.length (G.toVertex (G.left e) p) (G.toVertex (G.right e) p) = G.toVertex (G.right e) p := by
  have hl := G.toVertex_change (G.left e) (G.right e) p
  have hr := G.toVertex_change (G.right e) (G.left e) p
  rw [G.ends_cost] at hl
  rw [G.vertexCost_comm, G.ends_cost] at hr
  simp only [viaEnds, zero_add, sub_zero, sub_self]
  exact ⟨min_eq_left hl, min_eq_right hr⟩

theorem pageCost_ends (p : G.Point) (e : G.Edge) :
    G.pageCost p e 0 = G.toVertex (G.left e) p ∧ G.pageCost p e G.length = G.toVertex (G.right e) p := by
  cases p with
  | vertex v => exact G.viaEnds_at_vertices e (.vertex v)
  | inside i s =>
    by_cases h : e = i
    · subst i
      simp [pageCost, abs_of_nonneg s.property.1.le, abs_of_nonneg (sub_nonneg.mpr s.property.2.le)]
    · simpa only [pageCost, ite_eq_right h] using G.viaEnds_at_vertices e (.inside i s)

theorem routeLength_site (p : G.Point) (e : G.Edge) {t : ℝ} (ht : t ∈ Icc 0 G.length) :
    G.routeLength p (G.site e t) = G.pageCost p e t := by
  rcases ht.1.eq_or_lt with he | h₀
  · subst t
    exact G.site_zero e ▸ (G.pageCost_ends p e).1.symm
  rcases ht.2.eq_or_lt with he | h₁
  · subst t
    rw [G.site_end]
    exact (G.pageCost_ends p e).2.symm
  simp [site, h₀.not_ge, h₁.not_ge, routeLength]

theorem pageCost_change (p : G.Point) (e : G.Edge) (s t : ℝ) :
    G.pageCost p e t ≤ G.pageCost p e s + |s - t| := by
  have h (a b : ℝ) : G.viaEnds t a b ≤ G.viaEnds s a b + |s - t| := by
    rw [add_comm (G.viaEnds s a b)]
    simp only [viaEnds, add_min]
    exact min_le_min (by linarith only [neg_abs_le (s-t)])
      (by linarith only [le_abs_self (s-t)])
  cases p with
  | vertex v => exact h _ _
  | inside i u =>
    by_cases hi : e = i
    · simp only [pageCost, ite_eq_left hi]
      have hh := abs_sub_le t s (u : ℝ)
      rwa [abs_sub_comm t s, add_comm] at hh
    · simpa only [pageCost, ite_eq_right hi] using h (G.toVertex (G.left e) (.inside i u)) _

@[simp] theorem routeLength_self (p : G.Point) : G.routeLength p p = 0 := by
  cases p <;> simp [routeLength, toVertex, pageCost]

/-- A finite walk of given length using subsegments of the original closed edges. -/
inductive Walk : G.Point → G.Point → ℝ → Prop where
  | refl (p) : Walk p p 0
  | edge (i : G.Edge) {s t : ℝ} (hs : s ∈ Icc 0 G.length) (ht : t ∈ Icc 0 G.length) :
      Walk (G.site i s) (G.site i t) |s - t|
  | append {p q r a b} : Walk p q a → Walk q r b → Walk p r (a + b)

variable {G}

theorem Walk.reverse {p q : G.Point} {a : ℝ} (h : G.Walk p q a) : G.Walk q p a := by
  induction h with
  | refl p => exact .refl p
  | edge i hs ht => simpa only [abs_sub_comm] using Walk.edge i ht hs
  | append _ _ h₀ h₁ => simpa only [add_comm] using h₁.append h₀

theorem Walk.bounds_distance {p q : G.Point} {a : ℝ} (h : G.Walk p q a) (w : G.Point) :
    G.routeLength w q ≤ G.routeLength w p + a := by
  induction h with
  | refl => simp
  | edge i hs ht => simpa only [G.routeLength_site _ _ hs, G.routeLength_site _ _ ht]
      using G.pageCost_change w i _ _
  | append _ _ ih₀ ih₁ => linarith only [ih₀, ih₁]

variable (G)

theorem vertices_walk (u v : G.Vertex) : G.Walk (.vertex u) (.vertex v) (G.vertexCost u v) := by
  by_cases he : u = v
  · subst v
    simpa only [vertexCost_self] using Walk.refl (.vertex u : G.Point)
  obtain ⟨i, ⟨hl, hr⟩ | ⟨hl, hr⟩⟩ := G.adjacent u v he
  all_goals
    have h := Walk.edge i (show (0 : ℝ) ∈ Icc 0 G.length from ⟨le_rfl, G.positive.le⟩)
      (show G.length ∈ Icc 0 G.length from ⟨G.positive.le, le_rfl⟩)
    rw [G.site_zero, G.site_end, zero_sub, abs_neg, abs_of_pos G.positive, hl, hr] at h
    rw [vertexCost, ite_eq_right he]
    first | exact h | exact h.reverse

theorem walks_from_ends (i : G.Edge) (t : Ioo (0 : ℝ) G.length) :
    G.Walk (.vertex (G.left i)) (.inside i t) t ∧
    G.Walk (.vertex (G.right i)) (.inside i t) (G.length - t) := by
  have ht := Ioo_subset_Icc_self t.property
  constructor
  · simpa only [site_zero, site_inside, zero_sub, abs_neg, abs_of_pos t.property.1] using
      Walk.edge i (show (0 : ℝ) ∈ Icc 0 G.length from ⟨le_rfl, G.positive.le⟩) ht
  · simpa only [site_end, site_inside, abs_of_nonneg (sub_nonneg.mpr t.property.2.le)] using
      Walk.edge i (show G.length ∈ Icc 0 G.length from ⟨G.positive.le, le_rfl⟩) ht

theorem walk_toVertex (p : G.Point) (v : G.Vertex) : G.Walk p (.vertex v) (G.toVertex v p) := by
  cases p with
  | vertex u => exact (G.vertices_walk v u).reverse
  | inside i t =>
    obtain ⟨hl, hr⟩ := G.walks_from_ends i t
    simp only [toVertex, viaEnds]
    rcases le_total ((t : ℝ) + G.vertexCost v (G.left i)) (G.length - t + G.vertexCost v (G.right i)) with h | h
    · rw [min_eq_left h]
      exact hl.reverse.append (G.vertices_walk v _).reverse
    · rw [min_eq_right h]
      exact hr.reverse.append (G.vertices_walk v _).reverse

theorem exists_shortest_walk (p q : G.Point) : G.Walk p q (G.routeLength p q) := by
  cases q with
  | vertex v => exact G.walk_toVertex p v
  | inside e t =>
    have byEnds (w : G.Point) : G.Walk w (.inside e t)
        (G.viaEnds t (G.toVertex (G.left e) w) (G.toVertex (G.right e) w)) := by
      obtain ⟨hl, hr⟩ := G.walks_from_ends e t
      unfold viaEnds
      rcases le_total ((t : ℝ) + _) (G.length - t + _) with h | h
      · rw [min_eq_left h, add_comm]
        exact (G.walk_toVertex _ _).append hl
      · rw [min_eq_right h, add_comm]
        exact (G.walk_toVertex _ _).append hr
    cases p with
    | vertex u => exact byEnds (.vertex u)
    | inside i s =>
      by_cases h : e = i
      · subst i
        simpa only [routeLength, pageCost, ↓reduceIte, site_inside, abs_sub_comm (s : ℝ) t] using
          Walk.edge e (Ioo_subset_Icc_self s.property) (Ioo_subset_Icc_self t.property)
      · simpa only [routeLength, pageCost, ite_eq_right h] using byEnds (.inside i s)

theorem routeLength_comm (p q : G.Point) : G.routeLength p q = G.routeLength q p := by
  apply le_antisymm
  · simpa only [routeLength_self, zero_add] using (G.exists_shortest_walk q p).reverse.bounds_distance p
  · simpa only [routeLength_self, zero_add] using (G.exists_shortest_walk p q).reverse.bounds_distance q

theorem routeLength_triangle (p q r : G.Point) :
    G.routeLength p r ≤ G.routeLength p q + G.routeLength q r := (G.exists_shortest_walk q r).bounds_distance p

private theorem toVertex_inside_pos (v : G.Vertex) (e : G.Edge) (t : Ioo (0 : ℝ) G.length) :
    0 < G.toVertex v (.inside e t) :=
  lt_min (add_pos_of_pos_of_nonneg t.property.1 (G.vertexCost_nonneg _ _))
    (add_pos_of_pos_of_nonneg (sub_pos.mpr t.property.2) (G.vertexCost_nonneg _ _))

theorem eq_of_routeLength_zero {p q : G.Point} (h : G.routeLength p q = 0) : p = q := by
  cases p with
  | vertex u =>
    cases q with
    | vertex v =>
      by_contra hn
      have hne : v ≠ u := fun h ↦ hn (h ▸ rfl)
      have hz : G.length = 0 := by simpa only [routeLength, toVertex, vertexCost, ite_eq_right hne] using h
      exact G.positive.ne' hz
    | inside e t =>
      rw [G.routeLength_comm] at h
      exact ((G.toVertex_inside_pos u e t).ne' h).elim
  | inside i s =>
    cases q with
    | vertex v => exact ((G.toVertex_inside_pos v i s).ne' h).elim
    | inside e t =>
      by_cases he : e = i
      · subst i
        have hst : (t : ℝ) = s := by simpa only [routeLength, pageCost, ↓reduceIte, abs_eq_zero, sub_eq_zero] using h
        exact congrArg (Point.inside e) (Subtype.ext hst.symm)
      · have hp : 0 < G.routeLength (.inside i s) (.inside e t) := by
          simp only [routeLength, pageCost, ite_eq_right he, viaEnds, lt_min_iff]
          exact ⟨add_pos_of_pos_of_nonneg t.property.1 (G.toVertex_nonneg _ _),
            add_pos_of_pos_of_nonneg (sub_pos.mpr t.property.2) (G.toVertex_nonneg _ _)⟩
        exact (hp.ne' h).elim

noncomputable instance : MetricSpace G.Point where
  dist := G.routeLength
  dist_self := G.routeLength_self
  dist_comm := G.routeLength_comm
  dist_triangle := G.routeLength_triangle
  eq_of_dist_eq_zero := G.eq_of_routeLength_zero

end EquilateralGraph
end CurvatureSign.GraphCone
