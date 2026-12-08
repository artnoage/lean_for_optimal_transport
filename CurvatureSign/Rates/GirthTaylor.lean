module

public import CurvatureSign.Rates.GirthTetrahedralEdges
public import CurvatureSign.Rates.GirthFirstOrder

/-!
# The intrinsic girth of Taylor's link and its first-order rate

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EquilateralGraph EVIPaper EVIPaper.Sec2 EVIPaper.Sec5
open scoped ENNReal

/-- A closed curve visiting three pairwise d-separated points has variation at least
d + d + d. The segment passing the identified endpoints is included. -/
private theorem three_lengths_le_variation {X : Type*} [MetricSpace X] {p : ℝ → X}
    (hends : p 0 = p 2) {s t u : ℝ} (hs : s ∈ Icc 0 2) (ht : t ∈ Icc 0 2) (hu : u ∈ Icc 0 2)
    {d : ℝ≥0∞} (h₁ : d ≤ edist (p s) (p t)) (h₂ : d ≤ edist (p t) (p u))
    (h₃ : d ≤ edist (p u) (p s)) : d+d+d ≤ eVariationOn p (Icc 0 2) := by
  let V (a b : ℝ) := eVariationOn p (Icc a b)
  have interval {a b : ℝ} (hab : a ≤ b) : edist (p a) (p b) ≤ V a b :=
    eVariationOn.edist_le p (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  have join {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) : V a b + V b c = V a c := by
    simpa only [V,univ_inter] using eVariationOn.Icc_add_Icc p (s := univ) hab hbc (mem_univ b)
  have ordered {a b c : ℝ} (ha : 0 ≤ a) (hc : c ≤ 2) (hab : a ≤ b) (hbc : b ≤ c)
      (h₁ : d ≤ edist (p a) (p b)) (h₂ : d ≤ edist (p b) (p c)) (h₃ : d ≤ edist (p c) (p a)) :
      d+d+d ≤ eVariationOn p (Icc 0 2) := by
    have wrap : d ≤ V c 2 + V 0 a := by
      apply (h₃.trans (edist_triangle (p c) (p 2) (p a))).trans
      exact add_le_add (interval hc) (hends ▸ interval ha)
    calc
      _ ≤ (V a b + V b c) + (V c 2 + V 0 a) :=
        add_le_add (add_le_add (h₁.trans (interval hab)) (h₂.trans (interval hbc))) wrap
      _ = ((V 0 a + V a b) + V b c) + V c 2 := by ac_rfl
      _ = _ := by rw [join ha hab, join (ha.trans hab) hbc, join (ha.trans (hab.trans hbc)) hc]
  have rev {x y : ℝ} (h : d ≤ edist (p x) (p y)) : d ≤ edist (p y) (p x) := edist_comm (p x) (p y) ▸ h
  rcases le_total s t with hst | hts
  · rcases le_total t u with htu | hut
    · exact ordered hs.1 hu.2 hst htu h₁ h₂ h₃
    rcases le_total s u with hsu | hus
    · exact ordered hs.1 ht.2 hsu hut (rev h₃) (rev h₂) (rev h₁)
    · exact ordered hu.1 ht.2 hus hst h₃ h₁ h₂
  · rcases le_total s u with hsu | hus
    · exact ordered ht.1 hu.2 hts hsu (rev h₁) (rev h₃) (rev h₂)
    rcases le_total t u with htu | hut
    · exact ordered ht.1 hs.2 htu hus h₂ h₃ h₁
    · exact ordered hu.1 hs.2 hut hts (rev h₂) (rev h₁) (rev h₃)

/-- The variational girth of an equilateral tetrahedral link is three edge lengths. -/
theorem tetrahedral_link_girth {l : ℝ} (hl : 0 < l) :
    linkGirth (tetrahedralGraph l hl).Point = ENNReal.ofReal (3*l) := by
  apply le_antisymm
  · obtain ⟨γ,η,hγ,hη,h₀,h₁,_⟩ := TetrahedralCycle.two_geodesics hl
    have hne : ¬ EqOn γ η (Icc 0 1) := by
      intro he
      have hh := he (show (1/3 : ℝ) ∈ Icc 0 1 by norm_num)
      rw [h₀,h₁] at hh
      exact (by decide : (0 : Fin 4) ≠ 1) (Point.vertex.inj hh)
    have H := linkGirth_le_two_dist hγ hη hne
    rw [(TetrahedralCycle.midpoint_routes hl).1, show 2*(3*l/2) = 3*l by ring] at H
    exact H
  · apply le_iInf
    rintro ⟨p,hp,hends,hinj⟩
    obtain ⟨v,w,z,hvw,hwz,hzv,⟨s,hs,hsv⟩,⟨t,ht,htw⟩,⟨u,hu,huz⟩⟩ :=
      tetrahedral_loop_three_vertices hl hp hends hinj
    have ed {v w : Fin 4} (h : v ≠ w) :
        edist (Point.vertex v : (tetrahedralGraph l hl).Point) (Point.vertex w) = ENNReal.ofReal l := by
      rw [edist_dist, tetrahedral_vertex_dist hl h]
    have H := three_lengths_le_variation (d := ENNReal.ofReal l) hends hs ht hu
      (by rw [hsv,htw,ed hvw]) (by rw [htw,huz,ed hwz]) (by rw [huz,hsv,ed hzv])
    rw [show 3*l = l+l+l by ring, ENNReal.ofReal_add (by positivity) hl.le,
      ENNReal.ofReal_add hl.le hl.le]
    exact H

theorem taylor_link_girth : linkGirth taylorGraph.Point = ENNReal.ofReal (3*taylorAngle) :=
  tetrahedral_link_girth ((half_pos pi_pos).trans taylorAngle_bounds.1)

theorem taylor_link_girth_gt_pi : ENNReal.ofReal π < linkGirth taylorGraph.Point := by
  rw [taylor_link_girth]
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg pi_pos.le).mpr (by linarith only [taylorAngle_bounds.1,pi_pos])

/-- Taylor clause of Theorem `t:firstorder`, with exact minimizers and both first-order estimates
on the full intrinsic cone. -/
theorem taylor_first_order {φ : PhysicalCone taylorGraph.Point → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hdom : (dom φ).Nonempty) (hlsc : LowerSemicontinuous φ)
    (hφ : MSConvex φ lam) : ∃ S, GeneratesEVI φ lam S ∧ FirstOrderSchemes φ lam S :=
  taylorLink.toArclengthGraph.t_firstorder taylor_link_girth_gt_pi hbot hdom hlsc hφ

end CurvatureSign.GraphCone
