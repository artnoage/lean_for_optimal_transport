module

public import CurvatureSign.GraphCones.TaylorArrivalTest

/-!
# The three sectors incident at the terminal ray of the Taylor cycle

The added sector uses the edge from vertex 2 to vertex 3. A short ray in
this sector sees every original cycle direction through vertex 2. This
gives the reflected Euclidean distance to each of the two old sectors.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

abbrev e23 : TetrahedralEdge := ⟨(2,3),by decide⟩
abbrev pole := vertex E.pos 2
noncomputable abbrev foot (d : ℝ) : E.Cone := rayPoint E.pole d
noncomputable abbrev highPoint (z : ℂ) : E.Cone := (E.G.linkEdge e23).chart z
noncomputable abbrev n := E.slope 2

theorem g_pole : E.g 2 = -1 := by
  have h := E.book.cycleEnergy_ray (cycle_period E.obtuse E.short) (E.l/2)
    (↑(E.l/2+E.book.β) : AddCircle (3*E.l)) (r := 1) zero_le_one
  change E.book.energy (coneLift _ (rayPoint _ 1)) = 1*E.circleValue _ at h
  rw [coneLift_ray _ _ zero_le_one,E.book.lowEmbedding_terminal,one_mul] at h
  change E.book.energy (E.book.foot 1) = _ at h
  rw [E.book.foot_energy zero_le_one] at h
  change E.circleValue (phase E.pos (vertex E.pos 2)) = -1
  rw [← (triangle_coordinates E.pos).2,phase_embedding]
  exact h.symm

theorem foot_energy {d : ℝ} (hd : 0 ≤ d) : E.energy (E.foot d) = -d := by
  rw [foot,energy,homogeneousExtension_ray _ _ hd]
  have hp : E.profile E.pole = E.g 2 := by change E.vertexValue 2 = _; simp [vertexValue]
  rw [hp,E.g_pole,mul_neg_one]

theorem old_profile_lower {u : E.G.Point} (hu : u ∈ range (embedding E.pos)) :
    -cos (dist E.pole u) ≤ E.profile u := by
  obtain ⟨u,rfl⟩ := hu
  rw [E.profile_embedding,show E.pole = embedding E.pos (↑(E.l/2+E.book.β) : AddCircle (3*E.l)) from
    (triangle_coordinates E.pos).2.symm,(embedding_isometry E.pos).dist_eq,dist_comm]
  exact le_max_right _ _

theorem near_pole_cases (u : E.G.Point) (hd : dist E.pole u < E.l) :
    u ∈ range (embedding E.pos) ∨ ∃ s ∈ Icc 0 E.l, u = E.G.site e23 s := by
  cases u with
  | vertex j =>
    change Fin 4 at j
    by_cases hj : (2:Fin 4) = j
    · subst j; exact Or.inl (E.old_vertex_mem (by decide))
    · exact False.elim (hd.ne (tetrahedral_vertex_dist E.pos hj))
  | inside e s =>
    have hs : (s:ℝ) ∈ Icc 0 E.l := Ioo_subset_Icc_self s.property
    rw [← E.G.site_inside e s] at hd ⊢
    by_cases he : e.val.2 = (3:Fin 4)
    · by_cases hi : e = e23
      · subst e; exact Or.inr ⟨s,hs,rfl⟩
      · have hleft : (2:Fin 4) ≠ e.val.1 := fun hh ↦ hi (Subtype.ext (Prod.ext hh.symm he))
        have hright : (2:Fin 4) ≠ e.val.2 := by rw [he]; decide
        have h := (dist_comm _ _).trans ((E.G.dist_to_vertex (E.G.site e s) (2:Fin 4)).trans
          (E.G.toVertex_other_edge (2:Fin 4) e hleft hright hs))
        rw [show dist E.pole (E.G.site e s) = _ from h] at hd
        exact False.elim (hd.not_ge (le_add_of_nonneg_right (le_min hs.1 (sub_nonneg.mpr hs.2))))
    · exact Or.inl (E.old_site_mem he hs)

theorem link_via_pole {u : E.G.Point} (hu : u ∈ range (embedding E.pos)) {a : ℝ}
    (ha : a ∈ Icc 0 (E.l/2)) :
    dist (E.G.site e23 a) u = a + dist E.pole u := by
  have had : a ∈ Icc 0 E.l := ⟨ha.1,by linarith only [ha.2,E.pos]⟩
  have hd : dist E.pole u ≤ dist (vertex E.pos 3) u := by
    obtain ⟨v,rfl⟩ := hu
    have he : retraction E.pos (vertex E.pos 3) = E.pole :=
      (congrArg (embedding E.pos) (show phase E.pos (vertex E.pos 3) =
        phase E.pos E.pole from rfl)).trans (retraction_fixes E.pos (E.old_vertex_mem (i := 2) (by decide)))
    simpa only [he,retraction_fixes E.pos (show embedding E.pos v ∈ range (embedding E.pos) from ⟨v,rfl⟩)] using
      retraction_nonexpansive E.pos (vertex E.pos 3) (embedding E.pos v)
  have onEdge (e : TetrahedralEdge) (hne : e23 ≠ e) {s : ℝ} (hs : s ∈ Icc 0 E.l) (he : E.G.site e s = u) :
      dist (E.G.site e23 a) u = a + dist E.pole u := by
    rw [dist_comm,← he,E.G.dist_different_edges hne hs had]
    have h₀ : E.G.toVertex (E.G.left e23) (E.G.site e s) = dist E.pole u := by
      rw [he,dist_comm]; exact (E.G.dist_to_vertex u (2:Fin 4)).symm
    have h₁ : E.G.toVertex (E.G.right e23) (E.G.site e s) = dist (vertex E.pos 3) u := by
      rw [he,dist_comm]; exact (E.G.dist_to_vertex u (3:Fin 4)).symm
    rw [EquilateralGraph.viaEnds,h₀,h₁,he,min_eq_left]
    change a + dist E.pole u ≤ E.l-a + dist (vertex E.pos 3) u
    linarith only [hd,ha.2]
  rw [embedding_range] at hu
  rcases hu with (⟨s,hs,h⟩ | ⟨s,hs,h⟩) | ⟨s,hs,h⟩
  · exact onEdge e01 (by decide) hs h
  · exact onEdge e12 (by decide) hs h
  · exact onEdge e02 (by decide) hs h

theorem quarter_arg {z : ℂ} (hv : 0 ≤ z.im) (hu : z.im < z.re) : z.arg ∈ Icc 0 (π/4) := by
  have ha := Complex.arg_nonneg_iff.mpr hv
  have hh := Complex.arg_le_pi_div_two_iff.mpr (Or.inl (hv.trans hu.le))
  refine ⟨ha,?_⟩
  by_contra! h
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith only [hh] : 0 ≤ π/2-z.arg) z.arg_le_pi
    (by linarith only [h] : π/2-z.arg ≤ z.arg)
  rw [cos_pi_div_two_sub] at hc
  have hh' := mul_le_mul_of_nonneg_left hc (norm_nonneg z)
  rw [Complex.norm_mul_sin_arg,Complex.norm_mul_cos_arg] at hh'
  exact hu.not_ge hh'

theorem high_old_sq {u : E.G.Point} (hu : u ∈ range (embedding E.pos)) (hθ : dist E.pole u ≤ π/2)
    {z : ℂ} (hz : z.arg ∈ Icc 0 (π/4)) {r : ℝ} (hr : 0 ≤ r) :
    dist (E.highPoint z) (rayPoint u r)^2 =
    (z.re-r*cos (dist E.pole u))^2 + (z.im+r*sin (dist E.pole u))^2 := by
  let θ := dist E.pole u
  have ha : z.arg ∈ Icc 0 (E.l/2) := ⟨hz.1,by linarith only [hz.2,E.obtuse]⟩
  change dist (rayPoint (E.G.site e23 z.arg) ‖z‖) (rayPoint u r)^2 = _
  rw [dist_sq_rayPoint _ _ (norm_nonneg _) hr,E.link_via_pole hu ha,min_eq_right
    (by linarith only [hz.2,hθ,pi_pos] : z.arg+dist E.pole u ≤ π),cos_add]
  have h₁ := Complex.norm_mul_cos_arg z
  have h₂ := Complex.norm_mul_sin_arg z
  have hh : z.re^2+z.im^2=‖z‖^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; ring
  linear_combination -(hh) - r^2*sin_sq_add_cos_sq θ -
    2*r*cos θ*h₁ + 2*r*sin θ*h₂

theorem near_foot_angle {d : ℝ} (hd : 0 < d) {y : E.Cone} (hy : dist (E.foot d) y < d) :
    dist E.pole (baseWithDefault E.pole y) < π/2 := by
  let u := baseWithDefault E.pole y
  have hs := dist_sq_rayPoint E.pole u hd.le (radius_nonneg y)
  rw [show rayPoint u (radius y) = y from rayPoint_coords E.pole y] at hs
  have hlt := (sq_lt_sq₀ dist_nonneg hd.le).mpr hy
  by_contra! h
  have hc := cos_le_cos_of_nonneg_of_le_pi (half_pos pi_pos).le (min_le_left π (dist E.pole u))
    (le_min (by linarith only [pi_pos]) h)
  rw [cos_pi_div_two] at hc
  have k := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith only [hd] : 0 ≤ 2*d) (radius_nonneg y)) hc
  change dist (rayPoint E.pole d) y ^ 2 < d^2 at hlt
  linarith only [hs,hlt,k,sq_nonneg (radius y)]

end CurvatureSign.GraphCone.TaylorPotential
