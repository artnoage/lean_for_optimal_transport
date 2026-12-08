module

public import CurvatureSign.GraphCones.FiniteLink
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Subdivision of a finite arclength graph

An original edge may be a loop or have a shorter route in the full graph. Its
arclength parameter preserves distances locally on the interval, one-sided at
the endpoints. Subdividing these parametrizations gives globally isometric closed
edges of arbitrarily small length in the same metric space.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Metric EVIPaper.Sec2

variable {Γ : Type*} [MetricSpace Γ]

/-- Arclength parametrization of an original graph edge, allowing identified endpoints. -/
structure ArclengthEdge (Γ : Type*) [MetricSpace Γ] where
  length : ℝ
  positive : 0 < length
  arc : ℝ → Γ
  embedded : InjOn arc (Ioo 0 length)
  local_arclength : ∀ x ∈ Icc 0 length, ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧
    ∀ s ∈ Icc 0 length ∩ U, ∀ t ∈ Icc 0 length ∩ U, dist (arc s) (arc t) = |s - t|

/-- A finite intrinsic metric graph, before its original arclength edges are subdivided. -/
structure ArclengthGraph (Γ : Type*) [MetricSpace Γ] where
  Edge : Type
  finite : Finite Edge
  edge : Edge → ArclengthEdge Γ
  vertices : Set Γ
  vertices_finite : vertices.Finite
  ends : ∀ i, (edge i).arc 0 ∈ vertices ∧ (edge i).arc (edge i).length ∈ vertices
  cover : ∀ z, z ∈ vertices ∨ ∃ i, z ∈ (edge i).arc '' Ioo 0 (edge i).length
  no_vertex : ∀ i, Disjoint vertices ((edge i).arc '' Ioo 0 (edge i).length)
  disjoint : ∀ i j, i ≠ j →
    Disjoint ((edge i).arc '' Ioo 0 (edge i).length) ((edge j).arc '' Ioo 0 (edge j).length)
  geodesic : GeodesicSpace Γ

namespace ArclengthEdge

theorem uniform_arclength (E : ArclengthEdge Γ) :
    ∃ δ > 0, ∀ s ∈ Icc 0 E.length, ∀ t ∈ Icc 0 E.length, |s - t| < δ →
      dist (E.arc s) (E.arc t) = |s - t| := by
  choose U hopen hmem hiso using (fun x : Icc 0 E.length ↦ E.local_arclength x x.property)
  have hcov : Icc 0 E.length ⊆ ⋃ x, U x :=
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hmem ⟨x, hx⟩⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcov
  refine ⟨δ, hδ, fun s hs t ht hst ↦ ?_⟩
  obtain ⟨i, hi⟩ := hball s hs
  exact hiso i s ⟨hs, hi (mem_ball_self hδ)⟩ t
    ⟨ht, hi (by simpa only [mem_ball, Real.dist_eq, abs_sub_comm t s] using hst)⟩

/-- A uniform subdivision of one original edge. -/
structure Partition (E : ArclengthEdge Γ) (bound : ℝ) where
  count : ℕ
  width : ℝ
  width_pos : 0 < width
  width_lt : width < bound
  total : count * width = E.length
  short_arclength : ∀ s ∈ Icc 0 E.length, ∀ t ∈ Icc 0 E.length, |s - t| ≤ width →
    dist (E.arc s) (E.arc t) = |s - t|

theorem exists_partition (E : ArclengthEdge Γ) {bound : ℝ} (hb : 0 < bound) :
    Nonempty (E.Partition bound) := by
  obtain ⟨δ, hδ, hlocal⟩ := E.uniform_arclength
  let d := min δ bound
  have hd : 0 < d := lt_min hδ hb
  obtain ⟨n, hn⟩ := exists_nat_gt (E.length / d)
  have hn' : 0 < (n : ℝ) := (div_pos E.positive hd).trans hn
  have hw : E.length / n < d := (div_lt_iff₀ hn').2 (by
    simpa only [mul_comm] using (div_lt_iff₀ hd).1 hn)
  exact ⟨⟨n, E.length / n, div_pos E.positive hn', hw.trans_le (min_le_right _ _),
    by field_simp, fun s hs t ht h ↦ hlocal s hs t ht (h.trans_lt (hw.trans_le (min_le_left _ _)))⟩⟩

namespace Partition

variable {E : ArclengthEdge Γ} {bound : ℝ} (P : E.Partition bound)

def cut (j : ℕ) : ℝ := j * P.width

@[simp] theorem cut_zero : P.cut 0 = 0 := by simp [cut]

@[simp] theorem cut_count : P.cut P.count = E.length := P.total

theorem cut_succ (j : ℕ) : P.cut (j + 1) = P.cut j + P.width := by
  simp [cut, add_mul]

theorem cut_strictMono : StrictMono P.cut := fun _ _ h ↦
  mul_lt_mul_of_pos_right (Nat.cast_lt.mpr h) P.width_pos

theorem cut_mem {j : ℕ} (hj : j ≤ P.count) : P.cut j ∈ Icc 0 E.length := by
  constructor
  · simpa only [cut_zero] using P.cut_strictMono.monotone (Nat.zero_le j)
  · simpa only [cut_count] using P.cut_strictMono.monotone hj

theorem cut_interior {j : ℕ} (hj : 0 < j) (hn : j < P.count) : P.cut j ∈ Ioo 0 E.length := by
  exact ⟨(P.cut_zero.symm.trans_lt (P.cut_strictMono hj)), (P.cut_strictMono hn).trans_eq P.cut_count⟩

def segment (k : Fin P.count) : LinkEdge Γ where
  length := P.width
  positive := P.width_pos
  arc s := E.arc (P.cut k + s)
  arclength s hs t ht := by
    have h₀ := (P.cut_mem k.isLt.le).1
    have h₁ := (P.cut_mem k.isLt).2
    rw [P.cut_succ] at h₁
    have mem (u : ℝ) (hu : u ∈ Icc 0 P.width) : P.cut k + u ∈ Icc 0 E.length :=
      ⟨add_nonneg h₀ hu.1, (add_le_add_right hu.2 _).trans h₁⟩
    have hab : |(P.cut k + s) - (P.cut k + t)| ≤ P.width := by
      rw [add_sub_add_left_eq_sub, abs_le]
      constructor <;> linarith only [hs.1, hs.2, ht.1, ht.2]
    simpa only [add_sub_add_left_eq_sub] using P.short_arclength _ (mem s hs) _ (mem t ht) hab

theorem segment_interior (k : Fin P.count) :
    (P.segment k).interiorPoints = E.arc '' Ioo (P.cut k) (P.cut (k.val + 1)) := by
  ext z
  rw [P.cut_succ]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨P.cut k + s, ⟨lt_add_of_pos_right _ hs.1, add_lt_add_right hs.2 _⟩, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨t - P.cut k, ⟨sub_pos.mpr ht.1, ?_⟩, ?_⟩
    · change t - P.cut k < P.width
      linarith only [ht.2]
    change E.arc (P.cut k + (t - P.cut k)) = E.arc t
    rw [add_sub_cancel]

theorem interior_subset (k : Fin P.count) :
    Ioo (P.cut k) (P.cut (k.val + 1)) ⊆ Ioo 0 E.length :=
  Ioo_subset_Ioo (P.cut_mem k.isLt.le).1 (P.cut_mem k.isLt).2

theorem cut_not_interior (k : Fin P.count) (j : ℕ) :
    P.cut j ∉ Ioo (P.cut k) (P.cut (k.val + 1)) := by
  intro h
  have h₀ := P.cut_strictMono.lt_iff_lt.mp h.1
  have h₁ := P.cut_strictMono.lt_iff_lt.mp h.2
  omega

theorem cell_unique (k l : Fin P.count) {t : ℝ}
    (hk : t ∈ Ioo (P.cut k) (P.cut (k.val + 1)))
    (hl : t ∈ Ioo (P.cut l) (P.cut (l.val + 1))) : k = l := by
  have h₀ := P.cut_strictMono.lt_iff_lt.mp (hk.1.trans hl.2)
  have h₁ := P.cut_strictMono.lt_iff_lt.mp (hl.1.trans hk.2)
  apply Fin.ext
  omega

private theorem interval_cover (a : ℕ → ℝ) {t : ℝ} (h₀ : a 0 ≤ t) (n : ℕ) (hn : t < a n) :
    ∃ k : Fin n, a k ≤ t ∧ t < a (k.val + 1) := by
  induction n with
  | zero => exact (not_lt_of_ge h₀ hn).elim
  | succ n ih =>
    by_cases h : t < a n
    · obtain ⟨k, hk⟩ := ih h
      exact ⟨k.castSucc, hk⟩
    · exact ⟨Fin.last n, le_of_not_gt h, hn⟩

theorem cover_interior {t : ℝ} (ht : t ∈ Ioo 0 E.length) :
    ∃ k : Fin P.count, t = P.cut k ∨ t ∈ Ioo (P.cut k) (P.cut (k.val + 1)) := by
  obtain ⟨k, hk, hk'⟩ := interval_cover P.cut (P.cut_zero.trans_le ht.1.le) P.count
    (ht.2.trans_eq P.cut_count.symm)
  exact ⟨k, hk.eq_or_lt.imp Eq.symm (fun h ↦ ⟨h, hk'⟩)⟩

end Partition
end ArclengthEdge

namespace ArclengthGraph

variable (G : ArclengthGraph Γ) {bound : ℝ}
variable (P : ∀ i, (G.edge i).Partition bound)

private theorem unique_interior {i j : G.Edge} {s t : ℝ}
    (hs : s ∈ Ioo 0 (G.edge i).length) (ht : t ∈ Ioo 0 (G.edge j).length)
    (he : (G.edge i).arc s = (G.edge j).arc t) : i = j ∧ s = t := by
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (G.disjoint i j hn) ⟨s, hs, he⟩ ⟨t, ht, rfl⟩
  subst j
  exact ⟨rfl, (G.edge i).embedded hs ht he⟩

def subdividedVertices : Set Γ :=
  G.vertices ∪ range (fun p : (i : G.Edge) × {k : Fin (P i).count // 0 < k.val} ↦
    (G.edge p.1).arc ((P p.1).cut p.2.val))

private theorem knot_mem (i : G.Edge) (k : ℕ) (hk : k ≤ (P i).count) :
    (G.edge i).arc ((P i).cut k) ∈ G.subdividedVertices P := by
  by_cases h₀ : k = 0
  · exact Or.inl (by simpa only [h₀, ArclengthEdge.Partition.cut_zero] using (G.ends i).1)
  by_cases h₁ : k = (P i).count
  · exact Or.inl (by simpa only [h₁, ArclengthEdge.Partition.cut_count] using (G.ends i).2)
  exact Or.inr ⟨⟨i, ⟨⟨k, lt_of_le_of_ne hk h₁⟩, Nat.pos_of_ne_zero h₀⟩⟩, rfl⟩

/-- Subdivision changes the edge and vertex tables and preserves the underlying metric space. -/
def subdivide : FiniteMetricLink Γ where
  Edge := (i : G.Edge) × Fin (P i).count
  finite := by
    let := G.finite
    infer_instance
  edge e := (P e.1).segment e.2
  vertices := G.subdividedVertices P
  vertices_finite := by
    let := G.finite
    exact G.vertices_finite.union (finite_range _)
  ends := by
    rintro ⟨i, k⟩
    constructor
    · change (G.edge i).arc ((P i).cut k + 0) ∈ _
      simpa only [add_zero] using G.knot_mem P i k k.isLt.le
    · change (G.edge i).arc ((P i).cut k + (P i).width) ∈ _
      simpa only [ArclengthEdge.Partition.cut_succ] using G.knot_mem P i (k.val + 1) k.isLt
  cover z := by
    rcases G.cover z with hv | ⟨i, t, ht, rfl⟩
    · exact Or.inl (Or.inl hv)
    obtain ⟨k, he | hmem⟩ := (P i).cover_interior ht
    · exact Or.inl (he ▸ G.knot_mem P i k k.isLt.le)
    · exact Or.inr ⟨⟨i, k⟩, (P i).segment_interior k ▸ ⟨t, hmem, rfl⟩⟩
  no_vertex := by
    rintro ⟨i, k⟩
    apply Set.disjoint_left.mpr
    intro z hv hz
    obtain ⟨t, ht, het⟩ := (P i).segment_interior k ▸ hz
    have ht' := (P i).interior_subset k ht
    rcases hv with hv | ⟨⟨j, ⟨l, hl⟩⟩, hel⟩
    · exact Set.disjoint_left.mp (G.no_vertex i) hv ⟨t, ht', het⟩
    · obtain ⟨rfl, he⟩ := G.unique_interior ((P j).cut_interior hl l.isLt) ht' (hel.trans het.symm)
      exact (P j).cut_not_interior k l (he ▸ ht)
  disjoint := by
    rintro ⟨i, k⟩ ⟨j, l⟩ hne
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨s, hs, hes⟩ := (P i).segment_interior k ▸ hz
    obtain ⟨t, ht, het⟩ := (P j).segment_interior l ▸ hz'
    obtain ⟨rfl, rfl⟩ := G.unique_interior ((P i).interior_subset k hs)
      ((P j).interior_subset l ht) (hes.trans het.symm)
    exact hne (congrArg (Sigma.mk i) ((P i).cell_unique k l hs ht))
  geodesic := G.geodesic

/-- Every finite arclength graph admits an isometric edge presentation below any
prescribed length bound. The original vertices remain vertices of the subdivision. -/
theorem exists_short_presentation {bound : ℝ} (hb : 0 < bound) :
    ∃ H : FiniteMetricLink Γ, G.vertices ⊆ H.vertices ∧ ∀ i, (H.edge i).length < bound := by
  let P (i : G.Edge) := Classical.choice ((G.edge i).exists_partition hb)
  exact ⟨G.subdivide P, fun _ hz ↦ Or.inl hz, fun i ↦ (P i.1).width_lt⟩

end ArclengthGraph

end CurvatureSign.GraphCone
