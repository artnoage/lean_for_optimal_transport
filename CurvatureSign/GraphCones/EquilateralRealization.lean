module

public import CurvatureSign.GraphCones.EquilateralLink

/-!
# Geodesics and closed edges of a realized multigraph

A shortest walk parametrized by arclength gives a geodesic in the route metric.
The vertices and open edge interiors then give the finite metric-link presentation.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.EquilateralGraph

open Set EVIPaper.Sec2

variable (G : EquilateralGraph)

theorem dist_site (e : G.Edge) {s t : ℝ} (hs : s ∈ Icc 0 G.length) (ht : t ∈ Icc 0 G.length) :
    dist (G.site e s) (G.site e t) = |s - t| := by
  change G.routeLength _ _ = _
  rw [G.routeLength_site _ _ ht]
  rcases hs.1.eq_or_lt with he | h₀
  · subst s
    rw [G.site_zero]
    simp only [pageCost, viaEnds, vertexCost_self, G.vertexCost_comm (G.right e), G.ends_cost,
      add_zero, zero_sub, abs_neg, abs_of_nonneg ht.1]
    exact min_eq_left (by linarith only [ht.2])
  rcases hs.2.eq_or_lt with he | h₁
  · subst s
    rw [G.site_end]
    simp only [pageCost, viaEnds, vertexCost_self, G.ends_cost, add_zero, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact min_eq_right (by linarith only [ht.1])
  simp only [site, dite_eq_right h₀.not_ge, dite_eq_right h₁.not_ge, pageCost, ↓reduceIte,
    abs_sub_comm t s]

private structure ArclengthPath {X : Type*} [MetricSpace X] (p q : X) (length : ℝ) where
  nonneg : 0 ≤ length
  path : ℝ → X
  start : path 0 = p
  finish : path length = q
  bound : ∀ s ∈ Icc 0 length, ∀ t ∈ Icc 0 length, dist (path s) (path t) ≤ |s-t|

namespace ArclengthPath

variable {X : Type*} [MetricSpace X] {p q r : X} {a b : ℝ}

private def reverse (P : ArclengthPath p q a) : ArclengthPath q p a where
  nonneg := P.nonneg
  path t := P.path (a-t)
  start := by simpa only [sub_zero] using P.finish
  finish := by simpa only [sub_self] using P.start
  bound := by
    intro s hs t ht
    have mem (u : ℝ) (hu : u ∈ Icc 0 a) : a-u ∈ Icc 0 a := ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩
    simpa only [sub_sub_sub_cancel_left, abs_sub_comm t s] using P.bound _ (mem _ hs) _ (mem _ ht)

private noncomputable def append (P : ArclengthPath p q a) (Q : ArclengthPath q r b) : ArclengthPath p r (a+b) where
  nonneg := add_nonneg P.nonneg Q.nonneg
  path t := if t ≤ a then P.path t else Q.path (t-a)
  start := by simpa only [ite_eq_left P.nonneg] using P.start
  finish := by
    rcases Q.nonneg.eq_or_lt with he | hb
    · subst b
      simpa only [add_zero, ite_eq_left (le_refl a), P.finish, Q.start] using Q.finish
    · simp [not_le.mpr (lt_add_of_pos_right a hb), Q.finish]
  bound := by
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · simpa only [dist_comm, abs_sub_comm] using this t ht s hs (le_of_not_ge hst)
    by_cases hta : t ≤ a
    · simp only [ite_eq_left hta, ite_eq_left (hst.trans hta)]
      exact P.bound _ ⟨hs.1, hst.trans hta⟩ _ ⟨ht.1, hta⟩
    have ht' : t-a ∈ Icc 0 b := ⟨sub_nonneg.mpr (le_of_not_ge hta), by linarith only [ht.2]⟩
    by_cases hsa : s ≤ a
    · simp only [ite_eq_left hsa, ite_eq_right hta]
      have h := dist_triangle (P.path s) q (Q.path (t-a))
      have hl := P.bound s ⟨hs.1, hsa⟩ a ⟨P.nonneg, le_rfl⟩
      have hr := Q.bound 0 ⟨le_rfl, Q.nonneg⟩ _ ht'
      rw [P.finish, abs_of_nonpos (sub_nonpos.mpr hsa)] at hl
      rw [Q.start, zero_sub, abs_neg, abs_of_nonneg ht'.1] at hr
      rw [abs_of_nonpos (sub_nonpos.mpr hst)]
      linarith only [hl, hr, h]
    · simp only [ite_eq_right hsa, ite_eq_right hta]
      have hs' : s-a ∈ Icc 0 b := ⟨sub_nonneg.mpr (le_of_not_ge hsa), by linarith only [hs.2]⟩
      simpa only [sub_sub_sub_cancel_right] using Q.bound _ hs' _ ht'

/-- Concatenate two parametrized paths that travel at speed at most one on
their respective intervals. This also allows either interval to have length zero. -/
theorem _root_.CurvatureSign.join_lipschitz_intervals (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : ℝ → X} (hjoin : f a = g 0) (hf : LipschitzOnWith 1 f (Icc 0 a))
    (hg : LipschitzOnWith 1 g (Icc 0 b)) :
    ∃ h : ℝ → X, h 0 = f 0 ∧ h (a+b) = g b ∧ LipschitzOnWith 1 h (Icc 0 (a+b)) := by
  have mkPath {c : ℝ} (hc : 0 ≤ c) (u : ℝ → X) (hu : LipschitzOnWith 1 u (Icc 0 c)) :
      ArclengthPath (u 0) (u c) c :=
    ⟨hc,u,rfl,rfl,fun s hs t ht ↦ by
      simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using hu.dist_le_mul s hs t ht⟩
  let P := mkPath ha f hf
  have Q : ArclengthPath (f a) (g b) b := hjoin.symm ▸ mkPath hb g hg
  let R := P.append Q
  refine ⟨R.path,R.start,R.finish,lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht ↦ ?_⟩
  simpa only [NNReal.coe_one,one_mul,Real.dist_eq] using R.bound s hs t ht

private theorem realizes (P : ArclengthPath p q a) (ha : dist p q = a)
    {s t : ℝ} (hs : s ∈ Icc 0 a) (ht : t ∈ Icc 0 a) : dist (P.path s) (P.path t) = |s-t| := by
  wlog hst : s ≤ t generalizing s t
  · simpa only [dist_comm, abs_sub_comm] using this ht hs (le_of_not_ge hst)
  refine le_antisymm (P.bound s hs t ht) ?_
  have hl := P.bound 0 ⟨le_rfl, P.nonneg⟩ s hs
  have hr := P.bound t ht a ⟨P.nonneg, le_rfl⟩
  rw [P.start, zero_sub, abs_neg, abs_of_nonneg hs.1] at hl
  rw [P.finish, abs_of_nonpos (sub_nonpos.mpr ht.2)] at hr
  rw [abs_of_nonpos (sub_nonpos.mpr hst)]
  linarith only [hl, hr, dist_triangle p (P.path s) q, dist_triangle (P.path s) (P.path t) q, ha]

private theorem geodesic_param (P : ArclengthPath p q a) (ha : dist p q = a) :
    IsGeodesicBetween (fun t ↦ P.path (t*a)) p q := by
  let γ := fun t : ℝ ↦ P.path (t*a)
  have h₀ : γ 0 = p := by simpa only [γ, zero_mul] using P.start
  have h₁ : γ 1 = q := by simpa only [γ, one_mul] using P.finish
  change IsGeodesicBetween γ p q
  refine ⟨⟨fun s hs t ht ↦ ?_⟩, h₀, h₁⟩
  have mem (x : ℝ) (hx : x ∈ Icc 0 1) : x*a ∈ Icc 0 a :=
    ⟨mul_nonneg hx.1 P.nonneg, (mul_le_mul_of_nonneg_right hx.2 P.nonneg).trans_eq (one_mul _)⟩
  rw [h₀, h₁, ha]
  simpa only [γ, ← sub_mul, abs_mul, abs_of_nonneg P.nonneg, abs_sub_comm s t] using
    P.realizes ha (mem s hs) (mem t ht)

private theorem geodesic (P : ArclengthPath p q a) (ha : dist p q = a) :
    ∃ γ, IsGeodesicBetween γ p q := ⟨_, P.geodesic_param ha⟩

private noncomputable def ofGeodesic {γ : ℝ → X} (h : IsGeodesicBetween γ p q) :
    ArclengthPath p q (dist p q) := by
  by_cases hp : p = q
  · subst q
    exact ⟨dist_nonneg, fun _ ↦ p, rfl, rfl, fun _ _ _ _ ↦ (dist_self p).trans_le (abs_nonneg _)⟩
  have hd := dist_pos.mpr hp
  refine ⟨hd.le, fun t ↦ γ (t / dist p q), by simpa using h.2.1, ?_, ?_⟩
  · simpa only [div_self hd.ne'] using h.2.2
  · intro s hs t ht
    have mem {v : ℝ} (hv : v ∈ Icc 0 (dist p q)) : v / dist p q ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hv.1 hd.le, (div_le_one hd).mpr hv.2⟩
    rw [h.1.dist_eq _ (mem hs) _ (mem ht), h.2.1, h.2.2, ← sub_div, abs_div,
      abs_of_pos hd, div_mul_cancel₀ _ hd.ne', abs_sub_comm]

/-- Two supplied geodesics concatenate whenever their lengths add to the
distance between their outer endpoints. Zero-length segments are allowed. -/
theorem _root_.CurvatureSign.GraphCone.exists_geodesic_join_of_dist_add
    {α β : ℝ → X} (ha : IsGeodesicBetween α p q) (hb : IsGeodesicBetween β q r)
    (h : dist p q + dist q r = dist p r) : ∃ γ, IsGeodesicBetween γ p r :=
  ((ofGeodesic ha).append (ofGeodesic hb)).geodesic h.symm

/-- In a geodesic space, any point realizing equality in the endpoint
triangle lies on a shortest path at its distance parameter. -/
theorem _root_.CurvatureSign.GraphCone.exists_geodesic_through_of_dist_add
    (hg : GeodesicSpace X) (h : dist p q + dist q r = dist p r) :
    ∃ γ : ℝ → X, IsGeodesicBetween γ p r ∧ γ (dist p q / dist p r) = q := by
  by_cases hpr : p = r
  · subst r
    have hpq : p = q := dist_eq_zero.mp (by
      rw [dist_self, dist_comm q p] at h
      linarith)
    subst q
    exact ⟨fun _ ↦ p, ⟨isGeodesic_const _, rfl, rfl⟩, rfl⟩
  obtain ⟨α, ha⟩ := hg.exists_geodesic p q
  obtain ⟨β, hb⟩ := hg.exists_geodesic q r
  let P := ofGeodesic ha
  let Q := ofGeodesic hb
  refine ⟨_, (P.append Q).geodesic_param h.symm, ?_⟩
  have hparam : dist p q / dist p r * (dist p q + dist q r) = dist p q := by
    rw [h, div_mul_cancel₀ _ (dist_pos.mpr hpr).ne']
  change (P.append Q).path (dist p q / dist p r * (dist p q + dist q r)) = q
  rw [hparam]
  change (if dist p q ≤ dist p q then P.path (dist p q) else _) = q
  rw [ite_eq_left le_rfl, P.finish]

end ArclengthPath

private noncomputable def increasingPath (i : G.Edge) {u v : ℝ} (hu : u ∈ Icc 0 G.length)
    (hv : v ∈ Icc 0 G.length) (huv : u ≤ v) : ArclengthPath (G.site i u) (G.site i v) (v-u) where
  nonneg := sub_nonneg.mpr huv
  path t := G.site i (u+t)
  start := by simp
  finish := by simp
  bound := by
    intro s hs t ht
    have mem (x : ℝ) (hx : x ∈ Icc 0 (v-u)) : u+x ∈ Icc 0 G.length :=
      ⟨add_nonneg hu.1 hx.1, by linarith only [hv.2, hx.2]⟩
    rw [G.dist_site i (mem _ hs) (mem _ ht), add_sub_add_left_eq_sub]

private theorem path_of_walk {p q : G.Point} {a : ℝ} (h : G.Walk p q a) : Nonempty (ArclengthPath p q a) := by
  induction h with
  | refl p => exact ⟨⟨le_rfl, fun _ ↦ p, rfl, rfl, fun s _ t _ ↦ by simp⟩⟩
  | @edge i s t hs ht =>
    rcases le_total s t with huv | hvu
    · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
      exact ⟨G.increasingPath i hs ht huv⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
      exact ⟨(G.increasingPath i ht hs hvu).reverse⟩
  | append _ _ ih₀ ih₁ =>
    obtain ⟨P⟩ := ih₀
    obtain ⟨Q⟩ := ih₁
    exact ⟨P.append Q⟩

theorem geodesic : GeodesicSpace G.Point where
  exists_geodesic p q := by
    obtain ⟨P⟩ := G.path_of_walk (G.exists_shortest_walk p q)
    exact P.geodesic rfl

noncomputable def linkEdge (i : G.Edge) : LinkEdge G.Point where
  length := G.length
  positive := G.positive
  arc := G.site i
  arclength _ hs _ ht := G.dist_site i hs ht

theorem mem_interior_iff (i : G.Edge) (z : G.Point) : z ∈ (G.linkEdge i).interiorPoints ↔
    ∃ t : Ioo (0 : ℝ) G.length, z = .inside i t := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨⟨t, ht⟩, he.symm.trans (G.site_inside i ⟨t, ht⟩)⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, t.property, G.site_inside i t⟩

noncomputable def finiteMetricLink : FiniteMetricLink G.Point where
  Edge := G.Edge
  finite := G.edges_finite
  edge := G.linkEdge
  vertices := range Point.vertex
  vertices_finite := by
    let := G.vertices_finite
    exact finite_range _
  ends i := ⟨⟨G.left i, (G.site_zero i).symm⟩, ⟨G.right i, (G.site_end i).symm⟩⟩
  cover
    | .vertex v => Or.inl ⟨v, rfl⟩
    | .inside i t => Or.inr ⟨i, (G.mem_interior_iff _ _).mpr ⟨t, rfl⟩⟩
  no_vertex i := by
    apply Set.disjoint_left.mpr
    intro z hv hz
    obtain ⟨v, hv⟩ := hv
    obtain ⟨t, ht⟩ := (G.mem_interior_iff _ _).mp hz
    have h := hv.trans ht
    cases h
  disjoint i j hn := Set.disjoint_left.mpr fun _ hi hj ↦ by
    obtain ⟨t, rfl⟩ := (G.mem_interior_iff _ _).mp hi
    obtain ⟨s, he⟩ := (G.mem_interior_iff _ _).mp hj
    exact hn (Point.inside.inj he).1
  geodesic := G.geodesic

end CurvatureSign.GraphCone.EquilateralGraph
