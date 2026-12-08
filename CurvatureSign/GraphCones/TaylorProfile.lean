module

public import CurvatureSign.GraphCones.TaylorEnergy

/-!
# Lipschitz continuity and angular separation for the Taylor extension

Two directions separated by at least π cannot both be close to the old
cycle. A direction outside that neighborhood has unit energy at least C.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

noncomputable def lipBound := E.book.C+(E.H+E.book.C)/sin E.l

theorem C_le_lipBound : E.book.C ≤ E.lipBound := le_add_of_nonneg_right
  (div_nonneg (by linarith only [E.H_pos,E.book.two_le_C]) E.sin_pos.le)

theorem H_le_lipBound : E.H ≤ E.lipBound := by
  have h : E.H*sin E.l ≤ E.H := mul_le_of_le_one_right E.H_pos.le (sin_le_one _)
  have h' : E.H ≤ (E.H+E.book.C)/sin E.l := (le_div_iff₀ E.sin_pos).mpr (by linarith only [h,E.book.two_le_C])
  unfold lipBound
  linarith only [h',E.book.two_le_C]

theorem H_ge_C : E.book.C ≤ E.H := E.H_cos.trans (mul_le_of_le_one_right E.H_pos.le
  (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩))

theorem profile_bound (u : E.G.Point) : |E.profile u| ≤ E.lipBound := by
  cases u with
  | vertex v =>
    change |E.vertexValue v| ≤ _
    unfold vertexValue
    split
    · rw [abs_of_pos E.H_pos]; exact E.H_le_lipBound
    · exact (E.old_bound _).trans E.C_le_lipBound
  | inside e s =>
    change |if e.val.2 = (3:Fin 4) then E.addedValue e.val.1 s else E.oldValue (.inside e s)| ≤ _
    split
    · unfold addedValue
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul,abs_of_pos (E.slope_pos _)]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)).trans
        (E.old_bound _)) ((mul_le_of_le_one_right (E.slope_pos _).le (abs_le.mpr ⟨neg_one_le_sin _,sin_le_one _⟩)).trans (E.slope_le _))
    · exact (E.old_bound _).trans E.C_le_lipBound

theorem profile_lip (u v : E.G.Point) : |E.profile u-E.profile v| ≤ E.lipBound*dist u v := by
  apply E.G.lip_of_edge_lip
  intro e s hs t ht
  rw [E.profile_site e hs,E.profile_site e ht]
  by_cases he : e.val.2 = 3
  · rw [ite_eq_left he,ite_eq_left he,addedValue,addedValue,add_sub_add_comm,← mul_sub,← mul_sub]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (E.slope_pos _),lipBound,add_mul]
    exact add_le_add (mul_le_mul (E.old_bound _) (abs_cos_sub_cos_le _ _) (abs_nonneg _)
      (by linarith only [E.book.two_le_C])) (mul_le_mul (E.slope_le _) (abs_sin_sub_sin_le _ _)
      (abs_nonneg _) ((E.slope_pos e.val.1).le.trans (E.slope_le e.val.1)))
  · rw [ite_eq_right he,ite_eq_right he]
    have h := E.old_lip (E.G.site e s) (E.G.site e t)
    rw [E.G.dist_site e hs ht] at h
    exact h.trans (mul_le_mul_of_nonneg_right E.C_le_lipBound (abs_nonneg _))

theorem energy_lipschitz : ∃ L ≥ 0, ∀ x y, |E.energy x-E.energy y| ≤ L*dist x y := by
  have hL : 0 ≤ E.lipBound := (by linarith only [E.book.two_le_C] : 0 ≤ E.book.C).trans E.C_le_lipBound
  exact ⟨E.lipBound+E.lipBound*(π/2),add_nonneg hL (mul_nonneg hL (half_pos pi_pos).le),
    homogeneousExtension_lip (vertex E.pos 2) hL E.profile_bound E.profile_lip⟩

theorem old_site_mem {e : TetrahedralEdge} (he : e.val.2 ≠ 3) {s : ℝ} (hs : s ∈ Icc 0 E.l) :
    E.G.site e s ∈ range (embedding E.pos) := by
  have h : ∀ i : TetrahedralEdge, i.val.2 ≠ 3 → i = e01 ∨ i = e12 ∨ i = e02 := by decide
  rw [embedding_range]
  rcases h e he with rfl | rfl | rfl
  · exact Or.inl (Or.inl ⟨s,hs,rfl⟩)
  · exact Or.inl (Or.inr ⟨s,hs,rfl⟩)
  · exact Or.inr ⟨s,hs,rfl⟩

theorem old_vertex_mem {i : Fin 4} (hi : i ≠ 3) : vertex E.pos i ∈ range (embedding E.pos) := by
  have h : ∀ j : Fin 4, j ≠ 3 → j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases h i hi with rfl | rfl | rfl
  · rw [← show E.G.site e01 0 = vertex E.pos 0 from E.G.site_zero e01]
    exact E.old_site_mem (by decide) ⟨le_rfl,E.pos.le⟩
  · rw [← show E.G.site e01 E.l = vertex E.pos 1 from E.G.site_end e01]
    exact E.old_site_mem (by decide) ⟨E.pos.le,le_rfl⟩
  · rw [← show E.G.site e12 E.l = vertex E.pos 2 from E.G.site_end e12]
    exact E.old_site_mem (by decide) ⟨E.pos.le,le_rfl⟩

theorem cycle_diameter {u v : E.G.Point} (hu : u ∈ range (embedding E.pos)) (hv : v ∈ range (embedding E.pos)) :
    dist u v ≤ E.book.β := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨v,rfl⟩ := hv
  rw [(embedding_isometry E.pos).dist_eq,← (E.book.lowEmbedding_isometry (cycle_period E.obtuse E.short) (E.l/2)).dist_eq]
  exact E.book.angular_bound _ _

theorem added_far {s : ℝ} (hs : s ∈ Icc E.η E.l) (i : Fin 4) : E.book.C ≤ E.addedValue i s := by
  have hsin : min (sin E.η) (sin E.l) ≤ sin s := by
    rcases le_or_gt s (π/2) with h | h
    · exact (min_le_left _ _).trans (sin_le_sin_of_le_of_le_pi_div_two (by linarith only [E.eta_pos,pi_pos]) h hs.1)
    · apply (min_le_right _ _).trans
      rw [← sin_pi_sub E.l,← sin_pi_sub s]
      exact sin_le_sin_of_le_of_le_pi_div_two (by linarith only [E.lt_pi,pi_pos]) (by linarith only [h]) (by linarith only [hs.2])
  have hh := (div_le_iff₀ E.min_sin_pos).mp (E.slope_bounds i).2
  have hpos := mul_le_mul_of_nonneg_left hsin (E.slope_pos i).le
  have hg : |E.g i*cos s| ≤ E.book.C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)).trans (E.old_bound _)
  unfold addedValue
  linarith only [hh,hpos,(abs_le.mp hg).1]

theorem near_cycle_or_high (u : E.G.Point) :
    (∃ z ∈ range (embedding E.pos), dist u z < E.η) ∨ E.book.C ≤ E.profile u := by
  have self (hz : u ∈ range (embedding E.pos)) : ∃ z ∈ range (embedding E.pos), dist u z < E.η :=
    ⟨u,hz,(dist_self _).trans_lt E.eta_pos⟩
  cases u with
  | vertex v =>
    change Fin 4 at v
    by_cases h : v = (3:Fin 4)
    · apply Or.inr
      change E.book.C ≤ (if (v:Fin 4) = 3 then E.H else E.g v)
      rw [ite_eq_left h]
      exact E.H_ge_C
    · exact Or.inl (self (E.old_vertex_mem h))
  | inside e s =>
    let hs : (s:ℝ) ∈ Icc 0 E.l := Ioo_subset_Icc_self s.property
    have heq := E.G.site_inside e s
    by_cases he : e.val.2 = (3:Fin 4)
    · rcases lt_or_ge (s:ℝ) E.η with h | h
      · have hleft := e.property.ne
        rw [he] at hleft
        refine Or.inl ⟨vertex E.pos e.val.1,E.old_vertex_mem hleft,?_⟩
        rw [← heq,show dist (E.G.site e s) (vertex E.pos e.val.1) = s from
          (E.G.dist_to_vertex _ _).trans (E.G.toVertex_site_left e hs)]
        exact h
      · apply Or.inr
        rw [← heq,E.profile_site e hs,ite_eq_left he]
        exact E.added_far ⟨h,hs.2⟩ _
    · exact Or.inl (self (heq ▸ E.old_site_mem he hs))

theorem opposite_sum {u v : E.G.Point} (h : π ≤ dist u v) : 0 ≤ E.profile u + E.profile v := by
  have lower (z : E.G.Point) : -E.book.C ≤ E.profile z := (abs_le.mp (E.old_bound z)).1.trans (E.profile_dominates z)
  rcases E.near_cycle_or_high u with ⟨x,hx,hux⟩ | hu
  · rcases E.near_cycle_or_high v with ⟨y,hy,hvy⟩ | hv
    · have h₁ := dist_triangle u x v
      have h₂ := dist_triangle x y v
      rw [dist_comm y v] at h₂
      have hη : 2*E.η+E.book.β < π := by unfold η; linarith only [E.book.short]
      linarith only [h₁,h₂,hux,hvy,E.cycle_diameter hx hy,h,hη]
    · linarith only [hv,lower u]
  · linarith only [hu,lower v]

end CurvatureSign.GraphCone.TaylorPotential
