module

public import CurvatureSign.GraphCones.TaylorChord

/-!
# One-sided bounds at the four vertex rays

At an original vertex its added page supplies the positive transverse term
that covers the largest possible negative transverse term from the cycle.
At the fourth vertex every incident page supports the same radial form.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

theorem lower_support (i : Fin 4) (u : E.G.Point) (hd : dist (vertex E.pos i) u ≤ E.l) :
    let s := dist (vertex E.pos i) u
    E.g i*cos s-E.slope i*sin s ≤ E.profile u := by
  let s := dist (vertex E.pos i) u
  have hs : s ∈ Icc 0 E.l := ⟨dist_nonneg,hd⟩
  have hc : 0 ≤ E.book.C := by linarith only [E.book.two_le_C]
  have hc' : 1-cos s ≤ s := by
    have h := abs_cos_sub_cos_le 0 s
    rwa [cos_zero,zero_sub,abs_neg,abs_of_nonneg hs.1,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))] at h
  have hg : (-E.g i)*(1-cos s) ≤ E.book.C*s :=
    (mul_le_mul_of_nonneg_right ((neg_le_abs _).trans (E.old_bound (vertex E.pos i)))
      (sub_nonneg.mpr (cos_le_one _))).trans (mul_le_mul_of_nonneg_left hc' hc)
  have hh := (div_le_iff₀ E.sin_pos).mp (E.slope_bounds i).1
  have hmul := mul_le_mul_of_nonneg_right hh (div_nonneg hs.1 E.pos.le)
  have hsin := mul_le_mul_of_nonneg_left (E.sin_chord hs) (E.slope_pos i).le
  rw [show 2*E.book.C*E.l*(s/E.l)=2*E.book.C*s by field_simp [E.pos.ne']] at hmul
  have hold := (abs_le.mp (E.old_lip (vertex E.pos i) u)).2
  change E.g i-E.oldValue u ≤ E.book.C*s at hold
  change E.g i*cos s-E.slope i*sin s ≤ _
  linarith only [hg,hmul,hsin,hold,E.profile_dominates u]

private theorem incident {i : Fin 4} {e : TetrahedralEdge} {s : ℝ} (hs : s ∈ Icc 0 E.l)
    (hd : dist (vertex E.pos i) (E.G.site e s) < E.l) : i = e.val.1 ∨ i = e.val.2 := by
  by_contra! h
  have hd' := (dist_comm _ _).trans ((E.G.dist_to_vertex (E.G.site e s) i).trans
    (E.G.toVertex_other_edge i e h.1 h.2 hs))
  rw [show dist (vertex E.pos i) (E.G.site e s) = _ from hd'] at hd
  exact (not_lt_of_ge (le_add_of_nonneg_right (le_min hs.1 (sub_nonneg.mpr hs.2)))) hd

theorem at_old_vertex {i : Fin 4} (hi : i ≠ 3) (u : E.G.Point) (hd : dist (vertex E.pos i) u < E.l) :
    u ∈ range (embedding E.pos) ∨ E.profile u =
      E.g i*cos (dist (vertex E.pos i) u)+E.slope i*sin (dist (vertex E.pos i) u) := by
  cases u with
  | vertex j =>
    change Fin 4 at j
    by_cases h : i = j
    · exact Or.inl (E.old_vertex_mem (h ▸ hi))
    · exact False.elim (hd.ne (tetrahedral_vertex_dist E.pos h))
  | inside e s =>
    have hs : (s:ℝ) ∈ Icc 0 E.l := Ioo_subset_Icc_self s.property
    rw [← E.G.site_inside e s] at hd ⊢
    by_cases he : e.val.2 = (3:Fin 4)
    · obtain h | h := E.incident hs hd
      · subst i
        have hh : dist (vertex E.pos e.val.1) (E.G.site e s) = s :=
          (dist_comm _ _).trans ((E.G.dist_to_vertex _ _).trans (E.G.toVertex_site_left e hs))
        exact Or.inr (by rw [hh,E.profile_site e hs,ite_eq_left he]; rfl)
      · exact False.elim (hi (h.trans he))
    · exact Or.inl (E.old_site_mem he hs)

theorem right_slope_nonneg (i : Fin 4) : 0 ≤ E.g i*sin E.l-E.slope i*cos E.l := by
  have hc := E.H_cos
  rw [abs_of_neg E.cos_neg] at hc
  have hg : -E.book.C ≤ E.g i := (abs_le.mp (E.old_bound (vertex E.pos i))).1
  have hv : (E.g i*sin E.l-E.slope i*cos E.l)*sin E.l = E.g i-E.H*cos E.l := by
    linear_combination E.g i * sin_sq_add_cos_sq E.l - cos E.l * E.slope_sin i
  exact nonneg_of_mul_nonneg_left (hv ▸ (by linarith only [hc,hg] : 0 ≤ E.g i-E.H*cos E.l)) E.sin_pos

theorem at_fourth_vertex (u : E.G.Point) (hd : dist (vertex E.pos 3) u < E.l) :
    E.H*cos (dist (vertex E.pos 3) u) ≤ E.profile u := by
  cases u with
  | vertex j =>
    change Fin 4 at j
    by_cases h : (3:Fin 4) = j
    · subst j
      rw [dist_self,cos_zero,mul_one]
      exact le_of_eq (by change E.H = E.vertexValue 3; simp [vertexValue])
    · exact False.elim (hd.ne (tetrahedral_vertex_dist E.pos h))
  | inside e s =>
    have hs : (s:ℝ) ∈ Icc 0 E.l := Ioo_subset_Icc_self s.property
    rw [← E.G.site_inside e s] at hd ⊢
    have he : e.val.2 = (3:Fin 4) := by
      obtain h | h := E.incident hs hd
      · have ho := e.property
        rw [← h] at ho
        have ht := e.val.2.isLt
        change (3:ℕ) < e.val.2.val at ho
        omega
      · exact h.symm
    have hh : dist (vertex E.pos 3) (E.G.site e s) = E.l-s := by
      rw [← he,dist_comm]
      exact (E.G.dist_to_vertex _ _).trans (E.G.toVertex_site_right e hs)
    rw [hh,E.profile_site e hs,ite_eq_left he]
    have ht := mul_nonneg (E.right_slope_nonneg e.val.1)
      (sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hs.2) (by linarith only [hs.1,E.lt_pi]))
    have hval : E.addedValue e.val.1 s = E.H*cos (E.l-s) +
        (E.g e.val.1*sin E.l-E.slope e.val.1*cos E.l)*sin (E.l-s) := by
      rw [← E.added_end e.val.1,addedValue,addedValue,cos_sub,sin_sub]
      linear_combination -(E.g e.val.1*cos (s:ℝ)+E.slope e.val.1*sin (s:ℝ))*sin_sq_add_cos_sq E.l
    linarith only [hval,ht]

theorem normalCoord_midpoint {Γ : Type*} [MetricSpace Γ] (q : Γ × Ioi (0 : ℝ))
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hm : γ ((a+b)/2) = positive q) :
    normalCoord q.1 (γ a) = normalCoord q.1 (γ b) := by
  have hmid : (a+b)/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith only [ha.1,hb.1],by linarith only [ha.2,hb.2]⟩
  have h₀ := hγ.dist_sq hmid ha
  have h₁ := hγ.dist_sq hmid hb
  rw [hm,speed_sq_frame] at h₀ h₁
  have hrad := radialCoord_midpoint q hγ ha hb hm
  apply (sq_eq_sq₀ (normalCoord_nonneg _ _) (normalCoord_nonneg _ _)).mp
  linear_combination h₀-h₁-(radialCoord q.1 (γ a)-radialCoord q.1 (γ b))*hrad

end CurvatureSign.GraphCone.TaylorPotential
