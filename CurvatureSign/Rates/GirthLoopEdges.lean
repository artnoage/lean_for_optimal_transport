module

public import CurvatureSign.Rates.GirthHemisphere
public import CurvatureSign.GraphCones.Subdivision

/-!
# Edges traversed by a simple closed curve

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real

variable {Γ : Type*} [MetricSpace Γ]

/-- Globally isometric edge charts in particular give local arclength charts. -/
def FiniteMetricLink.toArclengthGraph (G : FiniteMetricLink Γ) : ArclengthGraph Γ where
  Edge := G.Edge
  finite := G.finite
  edge i := {
    length := (G.edge i).length
    positive := (G.edge i).positive
    arc := (G.edge i).arc
    embedded := by
      intro s hs t ht he
      have h := (G.edge i).arclength s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)
      rw [he, dist_self] at h
      exact sub_eq_zero.mp (abs_eq_zero.mp h.symm)
    local_arclength := fun _ _ ↦ ⟨univ, isOpen_univ, mem_univ _, fun s hs t ht ↦
      (G.edge i).arclength s hs.1 t ht.1⟩ }
  vertices := G.vertices
  vertices_finite := G.vertices_finite
  ends := G.ends
  cover := G.cover
  no_vertex := G.no_vertex
  disjoint := G.disjoint
  geodesic := G.geodesic

/-- If a simple closed curve meets the interior of an isometric edge,
its image contains both endpoints. -/
theorem FiniteMetricLink.loop_edge_endpoints (G : FiniteMetricLink Γ) (i : G.Edge)
    {p : ℝ → Γ} (hp : ContinuousOn p (Icc 0 2)) (hends : p 0 = p 2)
    (hinj : InjOn p (Ico 0 2)) {b : ℝ} (hb : b ∈ Ioo 0 (G.edge i).length)
    (hvisit : (G.edge i).arc b ∈ p '' Icc 0 2) :
    (G.edge i).arc 0 ∈ p '' Icc 0 2 ∧ (G.edge i).arc (G.edge i).length ∈ p '' Icc 0 2 := by
  let E := G.edge i
  let K := p '' Icc (0 : ℝ) 2
  let A := Icc 0 E.length ∩ E.arc ⁻¹' K
  have hK : IsCompact K := isCompact_Icc.image_of_continuousOn hp
  have hchart : LipschitzOnWith 1 E.arc (Icc 0 E.length) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    simp [E.arclength s hs t ht, Real.dist_eq]
  have hA : IsCompact A := isCompact_Icc.of_isClosed_subset
    (hchart.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hK.isClosed) inter_subset_left
  have hbA : b ∈ A := ⟨Ioo_subset_Icc_self hb,hvisit⟩
  have both {r : ℝ} (hr : r ∈ Ioo 0 E.length) (hmem : r ∈ A) :
      (∃ s ∈ A, s < r) ∧ ∃ t ∈ A, r < t := by
    obtain ⟨δ,hδ,hloc⟩ := Metric.isOpen_iff.mp (G.edge_open i) (E.arc r) ⟨r,hr,rfl⟩
    obtain ⟨u,hu,v,hv,hne,heq,hnear⟩ :=
      simple_loop_two_near_points hp hends hinj hmem.2 hδ
    obtain ⟨s,hs,rfl⟩ := hloc hnear
    obtain ⟨t,ht,rfl⟩ := hloc (heq ▸ hnear)
    have hst : s ≠ t := fun h ↦ hne (congrArg E.arc h)
    have hsA : s ∈ A := ⟨Ioo_subset_Icc_self hs,hu⟩
    have htA : t ∈ A := ⟨Ioo_subset_Icc_self ht,hv⟩
    change dist (E.arc s) (E.arc r) = dist (E.arc t) (E.arc r) at heq
    rw [E.arclength _ hsA.1 _ hmem.1, E.arclength _ htA.1 _ hmem.1] at heq
    rcases abs_eq_abs.mp heq with he | he
    · exact (hst (by linarith)).elim
    rcases lt_or_gt_of_ne hst with h | h
    · exact ⟨⟨s,hsA,by linarith⟩, t,htA,by linarith⟩
    · exact ⟨⟨t,htA,by linarith⟩, s,hsA,by linarith⟩
  obtain ⟨m,hm,hmin⟩ := hA.exists_isLeast ⟨b,hbA⟩
  obtain ⟨n,hn,hmax⟩ := hA.exists_isGreatest ⟨b,hbA⟩
  have hm0 : m = 0 := by
    apply le_antisymm _ hm.1.1
    by_contra! hpos
    obtain ⟨s,hs,hlt⟩ := (both ⟨hpos,(hmin hbA).trans_lt hb.2⟩ hm).1
    exact hlt.not_ge (hmin hs)
  have hnL : n = E.length := by
    apply le_antisymm hn.1.2
    by_contra! hlt
    obtain ⟨t,ht,hgt⟩ := (both ⟨hb.1.trans_le (hmax hbA),hlt⟩ hn).2
    exact hgt.not_ge (hmax ht)
  constructor
  · simpa only [hm0] using (show E.arc m ∈ K from hm.2)
  · simpa only [hnL] using (show E.arc n ∈ K from hn.2)

end CurvatureSign.GraphCone
