module

public import CurvatureSign.Rates.GirthConfinement
public import CurvatureSign.GraphCones.EquilateralRealization
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Distinct shortest paths produce a short simple cycle

Girth is the infimum of the metric lengths of simple closed curves. Two
distinct constant-speed geodesics give one such curve of length at most
twice their endpoint distance. This supplies the angular separation at a cut.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone
open scoped NNReal ENNReal

variable {Γ : Type*} [MetricSpace Γ]

/-- Intrinsic girth, using total metric variation as length. A simple closed
curve is injective before its two endpoints are identified. The empty
infimum is infinity, so this definition includes trees and the point link. -/
noncomputable def linkGirth (Γ : Type*) [MetricSpace Γ] : ℝ≥0∞ :=
  ⨅ c : {p : ℝ → Γ // ContinuousOn p (Icc 0 2) ∧ p 0 = p 2 ∧ InjOn p (Ico 0 2)},
    eVariationOn c.1 (Icc 0 2)

/-- The two shortest paths can be restricted to a pair that coincide only
at their endpoints. Equality at different parameters is ruled out by the
common constant speed and common initial point. -/
private theorem split_distinct_geodesics {x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y)
    {t : ℝ} (ht : t ∈ Icc 0 1) (hne : γ t ≠ η t) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∃ e ∈ Icc (0 : ℝ) 1, s < e ∧
      γ s = η s ∧ γ e = η e ∧ ∀ u ∈ Ioo s e, γ u ≠ η u := by
  let C := {u ∈ Icc (0 : ℝ) 1 | γ u = η u}
  have hC : IsClosed C := isClosed_Icc.isClosed_eq hγ.1.continuousOn hη.1.continuousOn
  have hc : IsCompact C := isCompact_Icc.of_isClosed_subset hC (fun _ hu ↦ hu.1)
  have h₀ : (0 : ℝ) ∈ C := ⟨zero_mem_unit, hγ.2.1.trans hη.2.1.symm⟩
  have h₁ : (1 : ℝ) ∈ C := ⟨one_mem_unit, hγ.2.2.trans hη.2.2.symm⟩
  obtain ⟨s, hs, hmax⟩ := (hc.inter_right (isClosed_Iic (a := t))).exists_isGreatest
    ⟨0, h₀, ht.1⟩
  obtain ⟨e, he, hmin⟩ := (hc.inter_right (isClosed_Ici (a := t))).exists_isLeast
    ⟨1, h₁, ht.2⟩
  have hst : s < t := lt_of_le_of_ne hs.2 (fun h ↦ hne (h ▸ hs.1.2))
  have hte : t < e := lt_of_le_of_ne he.2 (fun h ↦ hne (h ▸ he.1.2))
  refine ⟨s, hs.1.1, e, he.1.1, hst.trans hte, hs.1.2, he.1.2, ?_⟩
  intro u hu h
  have huC : u ∈ C := ⟨⟨hs.1.1.1.trans hu.1.le, hu.2.le.trans he.1.1.2⟩, h⟩
  rcases le_total u t with hleft | hright
  · exact hu.1.not_ge (hmax ⟨huC, hleft⟩)
  · exact hu.2.not_ge (hmin ⟨huC, hright⟩)

private theorem path_parameter_eq {x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y) (hd : 0 < dist x y)
    {s t : ℝ} (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1) (h : γ s = η t) : s = t := by
  have h₁ := hγ.1.dist_zero_left hs
  have h₂ := hη.1.dist_zero_left ht
  rw [hγ.2.1, hγ.2.2, h] at h₁
  rw [hη.2.1, hη.2.2] at h₂
  exact mul_right_cancel₀ hd.ne' (h₁.symm.trans h₂)

/-- Glue the outward and return halves of a simple geodesic bigon. -/
private theorem simple_loop_of_bigon {x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y) (hd : 0 < dist x y)
    (hsep : ∀ t ∈ Ioo (0 : ℝ) 1, γ t ≠ η t) :
    ∃ p : ℝ → Γ, p 0 = p 2 ∧ InjOn p (Ico 0 2) ∧
      LipschitzOnWith (nndist x y) p (Icc 0 2) ∧
      p '' Icc 0 2 ⊆ γ '' Icc 0 1 ∪ η '' Icc 0 1 := by
  let p (t : ℝ) := if t ≤ 1 then γ t else η (2-t)
  have hf {t : ℝ} (ht : t ≤ 1) : p t = γ t := ite_eq_left ht
  have hb {t : ℝ} (ht : 1 < t) : p t = η (2-t) := ite_eq_right ht.not_ge
  have hret {t : ℝ} (h : 1 ≤ t) (h' : t ≤ 2) : 2-t ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr h', by linarith⟩
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · rw [hf (by norm_num : (0:ℝ) ≤ 1), hb (by norm_num : (1:ℝ) < 2), sub_self,
      hγ.2.1, hη.2.1]
  · intro s hs t ht heq
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs heq.symm (le_of_not_ge hst)).symm
    by_cases htl : t ≤ 1
    · exact path_parameter_eq hγ hγ hd ⟨hs.1, hst.trans htl⟩ ⟨ht.1, htl⟩
        ((hf (hst.trans htl)).symm.trans (heq.trans (hf htl)))
    have htr := lt_of_not_ge htl
    by_cases hsl : s ≤ 1
    · rw [hf hsl, hb htr] at heq
      have hpar := path_parameter_eq hγ hη hd ⟨hs.1, hsl⟩ (hret htr.le ht.2.le) heq
      exact (hsep s ⟨by linarith only [ht.2, hpar], by linarith only [htr, hpar]⟩
        (hpar ▸ heq)).elim
    · have hsr := lt_of_not_ge hsl
      rw [hb hsr, hb htr] at heq
      have hpar := path_parameter_eq hη hη hd (hret hsr.le hs.2.le) (hret htr.le ht.2.le) heq
      linarith
  · apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    wlog hst : s ≤ t generalizing s t
    · simpa only [dist_comm (p s) (p t), dist_comm s t] using this t ht s hs (le_of_not_ge hst)
    rw [coe_nndist, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]
    by_cases htl : t ≤ 1
    · rw [hf (hst.trans htl), hf htl, hγ.1.dist_eq s ⟨hs.1, hst.trans htl⟩ t ⟨ht.1, htl⟩,
        hγ.2.1, hγ.2.2, abs_of_nonneg (sub_nonneg.mpr hst), mul_comm]
    have htr := lt_of_not_ge htl
    by_cases hsl : s ≤ 1
    · rw [hf hsl, hb htr]
      have h₁ := hγ.1.dist_one_right (t := s) ⟨hs.1, hsl⟩
      have h₂ := hη.1.dist_one_right (hret htr.le ht.2)
      rw [hγ.2.1, hγ.2.2] at h₁
      rw [hη.2.1, hη.2.2] at h₂
      have htri := dist_triangle (γ s) y (η (2-t))
      rw [dist_comm y (η _), h₁, h₂] at htri
      linarith only [htri]
    · have hsr := lt_of_not_ge hsl
      rw [hb hsr, hb htr, hη.1.dist_eq _ (hret hsr.le hs.2) _ (hret htr.le ht.2),
        hη.2.1, hη.2.2, abs_of_nonpos (by linarith : 2-t-(2-s) ≤ 0)]
      linarith

  · rintro _ ⟨t, ht, rfl⟩
    by_cases h : t ≤ 1
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, (hf h).symm⟩
    · exact Or.inr ⟨2-t, hret (le_of_not_ge h) ht.2, (hb (lt_of_not_ge h)).symm⟩

/-- Any two unequal shortest paths give a simple closed curve of length at
most twice their common length. Common initial and terminal subpaths and
additional intersections are permitted. -/
theorem simple_loop_of_distinct_geodesics {x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y)
    (hne : ¬ EqOn γ η (Icc 0 1)) : ∃ p : ℝ → Γ,
      ContinuousOn p (Icc 0 2) ∧ p 0 = p 2 ∧ InjOn p (Ico 0 2) ∧
      p '' Icc 0 2 ⊆ γ '' Icc 0 1 ∪ η '' Icc 0 1 ∧
      eVariationOn p (Icc 0 2) ≤ ENNReal.ofReal (2 * dist x y) := by
  obtain ⟨t, ht, hne⟩ : ∃ t ∈ Icc (0 : ℝ) 1, γ t ≠ η t := by
    simpa only [EqOn, not_forall, exists_prop] using hne
  have hpos : 0 < dist x y := by
    by_contra! h
    have he := le_antisymm h dist_nonneg
    have hzero {ζ : ℝ → Γ} (hζ : IsGeodesicBetween ζ x y) : x = ζ t := by
      have hz := hζ.1.dist_zero_left ht
      rw [hζ.2.1, hζ.2.2, he, mul_zero] at hz
      exact dist_eq_zero.mp hz
    exact hne ((hzero hγ).symm.trans (hzero hη))
  obtain ⟨s, hs, e, he, hse, heqs, heqe, hsplit⟩ := split_distinct_geodesics hγ hη ht hne
  have hγ' := hγ.restrict hs he
  have hη' := hη.restrict hs he
  rw [← heqs, ← heqe] at hη'
  have hlen := hγ.1.dist_eq s hs e he
  rw [hγ.2.1, hγ.2.2, abs_of_pos (sub_pos.mpr hse)] at hlen
  have hpos' : 0 < dist (γ s) (γ e) := hlen ▸ mul_pos (sub_pos.mpr hse) hpos
  obtain ⟨p, hp, hinj, hlip, hsub⟩ := simple_loop_of_bigon hγ' hη' hpos' (by
    intro u hu
    apply hsplit
    constructor
    · linarith only [mul_pos hu.1 (sub_pos.mpr hse)]
    · linarith only [mul_lt_mul_of_pos_right hu.2 (sub_pos.mpr hse)])
  have hvar := hlip.comp_eVariationOn_le (mapsTo_id (Icc (0 : ℝ) 2))
  rw [Function.comp_id, eVariationOn_id_Icc, sub_zero] at hvar
  have hr : dist (γ s) (γ e) ≤ dist x y := hlen.trans_le
    (mul_le_of_le_one_left dist_nonneg (by linarith only [hs.1, he.2]))
  refine ⟨p, hlip.continuousOn, hp, hinj, ?_, hvar.trans ?_⟩
  · intro z hz
    rcases hsub hz with ⟨t, ht, ht'⟩ | ⟨t, ht, ht'⟩
    · exact Or.inl ⟨_, affine_mem_unit hs he ht, ht'⟩
    · exact Or.inr ⟨_, affine_mem_unit hs he ht, ht'⟩
  · rw [mul_comm, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
      coe_nndist]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hr) (by positivity)

theorem linkGirth_le_two_dist {x y : Γ} {γ η : ℝ → Γ}
    (hγ : IsGeodesicBetween γ x y) (hη : IsGeodesicBetween η x y)
    (hne : ¬ EqOn γ η (Icc 0 1)) : linkGirth Γ ≤ ENNReal.ofReal (2 * dist x y) := by
  obtain ⟨p, hcont, hp, hinj, _, hlen⟩ := simple_loop_of_distinct_geodesics hγ hη hne
  exact (iInf_le _ ⟨p, hcont, hp, hinj⟩).trans hlen

/-- The angular cut locus below the cone cutoff, defined by distinct
constant-speed shortest angular paths on the parameter interval. -/
def IsAngularCut (u v : Γ) : Prop :=
  dist u v < π ∧ ∃ γ η : ℝ → Γ, IsGeodesicBetween γ u v ∧
    IsGeodesicBetween η u v ∧ ¬ EqOn γ η (Icc 0 1)

/-- Two different inward directions at a common distance level produce
distinct shortest paths to the meeting point. -/
theorem distinct_geodesics_of_two_descents (hg : GeodesicSpace Γ) {c z u v : Γ}
    (hu : dist c u + dist u z = dist c z) (hv : dist c v + dist v z = dist c z)
    (hd : dist u z = dist v z) (hne : u ≠ v) :
    ∃ γ η : ℝ → Γ, IsGeodesicBetween γ c z ∧ IsGeodesicBetween η c z ∧
      ¬ EqOn γ η (Icc 0 1) := by
  have he : dist c u = dist c v := by linarith only [hu, hv, hd]
  obtain ⟨γ, hγ, h₁⟩ := exists_geodesic_through_of_dist_add hg hu
  obtain ⟨η, hη, h₂⟩ := exists_geodesic_through_of_dist_add hg hv
  rw [← he] at h₂
  refine ⟨γ, η, hγ, hη, fun h ↦ hne (h₁.symm.trans ((h ?_).trans h₂))⟩
  refine ⟨div_nonneg dist_nonneg dist_nonneg, ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := c) (y := z)) with hz | hz
  · simp [← hz]
  · exact (div_le_one hz).mpr (by linarith only [hu, dist_nonneg (x := u) (y := z)])

/-- Equal endpoint routes at an interior point of an edge are achieved
through opposite incident directions. Distances are intrinsic to the graph. -/
theorem FiniteMetricLink.distinct_geodesics_of_tied_routes (G : FiniteMetricLink Γ)
    (i : G.Edge) {θ : ℝ} (hθ : θ ∈ Ioo 0 (G.edge i).length)
    {c : Γ} (hc : c ∉ (G.edge i).points)
    (htie : θ + dist ((G.edge i).arc 0) c =
      (G.edge i).length - θ + dist ((G.edge i).arc (G.edge i).length) c) :
    ∃ γ η : ℝ → Γ, IsGeodesicBetween γ c ((G.edge i).arc θ) ∧
      IsGeodesicBetween η c ((G.edge i).arc θ) ∧ ¬ EqOn γ η (Icc 0 1) := by
  let E := G.edge i
  let δ := min θ (E.length-θ) / 2
  have hδ : 0 < δ := half_pos (lt_min hθ.1 (sub_pos.mpr hθ.2))
  have hL : δ ≤ θ := (half_le_self (le_min hθ.1.le (sub_nonneg.mpr hθ.2.le))).trans
    (min_le_left _ _)
  have hR : δ ≤ E.length-θ := (half_le_self (le_min hθ.1.le (sub_nonneg.mpr hθ.2.le))).trans
    (min_le_right _ _)
  have hminus : θ-δ ∈ Icc 0 E.length := ⟨sub_nonneg.mpr hL, by linarith only [hθ.2, hδ]⟩
  have hplus : θ+δ ∈ Icc 0 E.length := ⟨by linarith only [hθ.1, hδ], by linarith only [hR]⟩
  have hdist {s : ℝ} (hs : s ∈ Icc 0 E.length) : dist c (E.arc s) =
      min (s + dist (E.arc 0) c) (E.length-s + dist (E.arc E.length) c) := by
    rw [dist_comm, G.dist_edge_outside i hs hc]
  change θ + dist (E.arc 0) c = E.length-θ + dist (E.arc E.length) c at htie
  have hθ' := Ioo_subset_Icc_self hθ
  have hl : dist (E.arc (θ-δ)) (E.arc θ) = δ := by
    rw [E.arclength _ hminus _ hθ', sub_sub_cancel_left, abs_neg, abs_of_pos hδ]
  have hr : dist (E.arc (θ+δ)) (E.arc θ) = δ := by
    rw [E.arclength _ hplus _ hθ', add_sub_cancel_left, abs_of_pos hδ]
  apply distinct_geodesics_of_two_descents G.geodesic (u := E.arc (θ-δ)) (v := E.arc (θ+δ))
  · rw [hl, hdist hminus, hdist hθ', ← htie, min_self, min_eq_left (by linarith only [htie, hδ])]
    ring
  · rw [hr, hdist hplus, hdist hθ', htie, min_self, min_eq_right (by linarith only [htie, hδ])]
    ring
  · exact hl.trans hr.symm
  · intro heq
    have h := E.arclength _ hminus _ hplus
    rw [heq, dist_self] at h
    have hz := abs_eq_zero.mp h.symm
    linarith only [hz, hδ]

theorem IsAngularCut.angle_gt_half_pi {u v : Γ} (h : IsAngularCut u v)
    (hg : ENNReal.ofReal π < linkGirth Γ) : π / 2 < dist u v := by
  obtain ⟨_, γ, η, hγ, hη, hne⟩ := h
  have hlarge := hg.trans_le (linkGirth_le_two_dist hγ hη hne)
  have h' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg pi_pos.le).mp hlarge
  linarith

theorem radius_bounds_of_angular_cut (o : Γ) (hg : ENNReal.ofReal π < linkGirth Γ)
    {a x w : PhysicalCone Γ} {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesicBetween γ x w)
    {t : ℝ} (ht : t ∈ Icc 0 1)
    (hcut : IsAngularCut (baseWithDefault o a) (baseWithDefault o (γ t))) :
    max (radius a) (radius (γ t)) ≤ dist a x + dist x w ∧
      max (max (radius a) (radius x)) (radius w) ≤ 2 * (dist a x + dist x w) :=
  radius_bounds_of_right_angle o hγ ht (hcut.angle_gt_half_pi hg).le

end CurvatureSign.GraphCone
