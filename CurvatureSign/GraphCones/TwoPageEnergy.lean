module

public import CurvatureSign.GraphCones.TwoPageCycle
public import CurvatureSign.GraphCones.ThetaConvexity

/-!
# The energy on the triangular cycle in Taylor's cone

The two arcs from the midpoint to the opposite vertex give the two low pages.
Restricting the theta energy along their isometry preserves convexity and both
global proximal minimizers. The unit profile has arclength Lipschitz bound C.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

namespace ThetaBook

variable (T : ThetaBook) {P : ℝ} (hP : P = 2*T.β) (A : ℝ)

noncomputable def cycleEnergy (x : PhysicalCone (AddCircle P)) : ℝ :=
  T.energy (coneLift (T.lowEmbedding hP A) x)

theorem lowCone_isometry : Isometry (coneLift (T.lowEmbedding hP A)) :=
  coneLift_isometry (0 : AddCircle P) (T.lowEmbedding_isometry hP A)

theorem cycleEnergy_lipschitz : ∃ L ≥ 0, ∀ x y, |T.cycleEnergy hP A x - T.cycleEnergy hP A y| ≤
    L * dist x y := by
  obtain ⟨L,hL,h⟩ := T.energy_lipschitz
  refine ⟨L,hL,fun x y ↦ ?_⟩
  simpa only [cycleEnergy,(T.lowCone_isometry hP A).dist_eq] using
    h (coneLift (T.lowEmbedding hP A) x) (coneLift (T.lowEmbedding hP A) y)

theorem cycleEnergy_convex_on_chord {γ : ℝ → PhysicalCone (AddCircle P)} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ T.cycleEnergy hP A (γ t)) := by
  apply T.energy_convex_on_chord (γ := fun t ↦ coneLift (T.lowEmbedding hP A) (γ t))
  exact ⟨fun s hs t ht ↦ by simpa only [(T.lowCone_isometry hP A).dist_eq] using hγ.dist_eq s hs t ht⟩

theorem lowEmbedding_initial : T.lowEmbedding hP A (A : AddCircle P) = .vertex false := by
  have h := T.lowEmbedding_plus hP A (s := 0) ⟨le_rfl,T.positive.le⟩
  rw [add_zero] at h
  exact h.trans (T.graph.site_zero T.firstPage)

theorem lowEmbedding_terminal : T.lowEmbedding hP A ↑(A+T.β) = .vertex true :=
  (T.lowEmbedding_plus hP A ⟨T.positive.le,le_rfl⟩).trans (T.graph.site_end T.firstPage)

/-- This expression on the circle uses both distance coordinates, so it covers both arcs and their seams. -/
noncomputable def cycleProfile (u : AddCircle P) : ℝ :=
  max (T.C * cos (dist u (A : AddCircle P))) (-cos (dist u (↑(A+T.β) : AddCircle P)))

theorem cycleEnergy_ray (u : AddCircle P) {r : ℝ} (hr : 0 ≤ r) :
    T.cycleEnergy hP A (rayPoint u r) = r * T.cycleProfile A u := by
  rw [cycleEnergy,coneLift_ray _ _ hr,energy,homogeneousExtension_ray _ _ hr]
  congr 1
  obtain ⟨s,hs,hu⟩ := T.circle_pages hP A u
  have onPage (i : Fin T.m) (hi : i.val < 2) (he : T.lowEmbedding hP A u = T.graph.site i s) :
      T.profile (T.lowEmbedding hP A u) = T.cycleProfile A u := by
    have hf := T.lowEmbedding_isometry hP A
    have h₀ : dist u (A : AddCircle P) = s := by
      rw [← hf.dist_eq,he,T.lowEmbedding_initial hP A]
      exact (T.graph.dist_to_vertex _ false).trans (T.graph.toVertex_site_left i hs)
    have h₁ : dist u (↑(A+T.β) : AddCircle P) = T.β-s := by
      rw [← hf.dist_eq,he,T.lowEmbedding_terminal hP A]
      exact (T.graph.dist_to_vertex _ true).trans (T.graph.toVertex_site_right i hs)
    rw [he,T.profile_site i hs,planarEnergy,ite_eq_left hi,polar_re,component_polar,one_mul,one_mul,
      cycleProfile,h₀,h₁,show s-T.β=-(T.β-s) by ring,Real.cos_neg]
  rcases hu with hu | hu
  · exact onPage T.firstPage (by change 0 < 2; decide) (hu ▸ T.lowEmbedding_plus hP A hs)
  · exact onPage T.observerPage (by change 1 < 2; decide) (hu ▸ T.lowEmbedding_minus hP A hs)

theorem cycleProfile_bound (u : AddCircle P) : |T.cycleProfile A u| ≤ T.C := by
  have hc : 0 ≤ T.C := by linarith only [T.two_le_C]
  apply abs_le.mpr
  constructor
  · apply le_trans _ (le_max_left _ _)
    simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (neg_one_le_cos (dist u (A : AddCircle P))) hc
  · apply max_le
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (cos_le_one (dist u (A : AddCircle P))) hc
    · linarith only [neg_one_le_cos (dist u (↑(A+T.β) : AddCircle P)),T.two_le_C]

theorem cycleProfile_lip (u v : AddCircle P) :
    |T.cycleProfile A u - T.cycleProfile A v| ≤ T.C * dist u v := by
  have hc : 0 ≤ T.C := by linarith only [T.two_le_C]
  have h (o : AddCircle P) : |cos (dist u o) - cos (dist v o)| ≤ dist u v :=
    (abs_cos_sub_cos_le _ _).trans (abs_dist_sub_le u v o)
  unfold cycleProfile
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · rw [← mul_sub,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (h _) hc
  · rw [neg_sub_neg,abs_sub_comm]
    exact (h _).trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show 1 ≤ T.C by linarith only [T.two_le_C]) (dist_nonneg (x := u) (y := v)))

theorem cycle_two_minimizers {τ : ℝ} (hτ : 0 < τ) :
    let a := rayPoint (A : AddCircle P) (τ*T.epsilon)
    ∃ x y : PhysicalCone (AddCircle P), x ≠ y ∧
      IsMMStep (fun z ↦ (T.cycleEnergy hP A z : EReal)) τ a x ∧
      IsMMStep (fun z ↦ (T.cycleEnergy hP A z : EReal)) τ a y := by
  dsimp only
  let f := coneLift (T.lowEmbedding hP A)
  let z := T.arrivalVector τ
  let x := rayPoint (↑(A+z.arg) : AddCircle P) ‖z‖
  let y := rayPoint (↑(A-z.arg) : AddCircle P) ‖z‖
  let a := rayPoint (A : AddCircle P) (τ*T.epsilon)
  have hs := arg_mem_of_mem_closedSector T.positive (T.arrival_mem hτ.le)
  have hx : f x = T.arrivalPoint T.firstPage τ := by
    exact (coneLift_ray _ _ (norm_nonneg z)).trans (congrArg (fun u ↦ rayPoint u ‖z‖) (T.lowEmbedding_plus hP A hs))
  have hy : f y = T.arrivalPoint T.observerPage τ := by
    exact (coneLift_ray _ _ (norm_nonneg z)).trans (congrArg (fun u ↦ rayPoint u ‖z‖) (T.lowEmbedding_minus hP A hs))
  have ha : f a = T.anchor (τ*T.epsilon) := by
    exact (coneLift_ray _ _ (mul_nonneg hτ.le T.epsilon_spec.1.le)).trans
      (congrArg (fun u ↦ rayPoint u (τ*T.epsilon)) (T.lowEmbedding_initial hP A))
  have step (p : PhysicalCone (AddCircle P)) (hp : IsMMStep (fun q ↦ (T.energy q : EReal)) τ (f a) (f p)) :
      IsMMStep (fun q ↦ (T.cycleEnergy hP A q : EReal)) τ a p := by
    intro q
    simpa only [mmFunctional,f,(T.lowCone_isometry hP A).dist_eq,cycleEnergy] using hp (f q)
  have hij : T.firstPage ≠ T.observerPage := fun he ↦ Nat.zero_ne_one (congrArg Fin.val he)
  refine ⟨x,y,fun he ↦ (T.chartPoint_ne_of_pages hij (mul_pos hτ T.epsilon_spec.1) hτ)
    (hx.symm.trans ((congrArg f he).trans hy)),step x ?_,step y ?_⟩
  · rw [ha,hx]
    exact T.arrival_exact (by change 0 < 2; decide) hτ
  · rw [ha,hy]
    exact T.arrival_exact (by change 1 < 2; decide) hτ

end ThetaBook

namespace TetrahedralCycle

variable {l : ℝ} (ho : π/2 < l) (hs : l < 2*π/3)

noncomputable def cycleBook : ThetaBook where
  m := 3
  pages := le_rfl
  β := 3*l/2
  obtuse := by linarith only [ho,pi_pos]
  short := by linarith only [hs]

theorem cycle_period : 3*l = 2*(cycleBook ho hs).β := by change 3*l=2*(3*l/2); ring

noncomputable def triangleEnergy : PhysicalCone (AddCircle (3*l)) → ℝ :=
  (cycleBook ho hs).cycleEnergy (cycle_period ho hs) (l/2)

/-- The two distinguished circle coordinates map to the actual rays a_* and p in the tetrahedral link. -/
theorem triangle_coordinates (hl : 0 < l) :
    embedding hl (↑(l/2) : AddCircle (3*l)) = midpoint hl ∧
    embedding hl (↑(l/2+3*l/2) : AddCircle (3*l)) = vertex hl 2 := by
  constructor
  · rw [embedding_coe hl ⟨by linarith,by linarith⟩,trace_first hl (by linarith)]
  · rw [show l/2+3*l/2=2*l by ring,embedding_coe hl ⟨by linarith,by linarith⟩,
      trace_second hl (by linarith) le_rfl,show 2*l-l=l by ring]
    exact (G hl).site_end e12

theorem triangle_energy_properties :
    (∃ L ≥ 0, ∀ x y, |triangleEnergy ho hs x - triangleEnergy ho hs y| ≤ L * dist x y) ∧
    (∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun t ↦ triangleEnergy ho hs (γ t))) ∧
    ∀ τ > 0, ∃ x y, x ≠ y ∧
      IsMMStep (fun z ↦ (triangleEnergy ho hs z : EReal)) τ
        (rayPoint (↑(l/2) : AddCircle (3*l)) (τ*(cycleBook ho hs).epsilon)) x ∧
      IsMMStep (fun z ↦ (triangleEnergy ho hs z : EReal)) τ
        (rayPoint (↑(l/2) : AddCircle (3*l)) (τ*(cycleBook ho hs).epsilon)) y := by
  let T := cycleBook ho hs
  exact ⟨T.cycleEnergy_lipschitz (cycle_period ho hs) _,fun _ hγ ↦ T.cycleEnergy_convex_on_chord
    (cycle_period ho hs) _ hγ,fun _ hτ ↦ T.cycle_two_minimizers (cycle_period ho hs) _ hτ⟩

/-- Every extension with the two displayed energy comparisons inherits both
global minimizers at the original anchor. The fourth-vertex construction
must furnish these comparisons for its particular energy. -/
theorem extension_two_minimizers (hl : 0 < l) (φ : PhysicalCone (G hl).Point → ℝ)
    (agree : ∀ z, φ (coneLift (embedding hl) z) = triangleEnergy ho hs z)
    (dominate : ∀ z, triangleEnergy ho hs (coneLift (phase hl) z) ≤ φ z) {τ : ℝ} (hτ : 0 < τ) :
    let a := rayPoint (midpoint hl) (τ*(cycleBook ho hs).epsilon)
    ∃ x y, x ≠ y ∧ IsMMStep (fun z ↦ (φ z : EReal)) τ a x ∧ IsMMStep (fun z ↦ (φ z : EReal)) τ a y := by
  let e := coneLift (embedding hl)
  let p := coneLift (phase hl)
  let r := τ*(cycleBook ho hs).epsilon
  let a := rayPoint (↑(l/2) : AddCircle (3*l)) r
  have hr : 0 ≤ r := mul_nonneg hτ.le (cycleBook ho hs).epsilon_spec.1.le
  have ha : e a = rayPoint (midpoint hl) r := (coneLift_ray _ _ hr).trans
    (congrArg (fun u ↦ rayPoint u r) (triangle_coordinates hl).1)
  have hleft (z : PhysicalCone (AddCircle (3*l))) : p (e z) = z := by
    rcases z with ⟨_ | ⟨v,s⟩⟩
    · rfl
    · change PhysicalCone.positive (phase hl (embedding hl v),s) = PhysicalCone.positive (v,s)
      rw [phase_embedding]
  have step (x) (hx : IsMMStep (fun z ↦ (triangleEnergy ho hs z : EReal)) τ a x) :
      IsMMStep (fun z ↦ (φ z : EReal)) τ (e a) (e x) := by
    intro z
    have hd := coneLift_nonexpansive (vertex hl 0) (phase_nonexpansive hl) (e a) z
    change dist (p (e a)) (p z) ≤ dist (e a) z at hd
    rw [hleft] at hd
    have hp := hx (p z)
    simp only [mmFunctional,← EReal.coe_add,EReal.coe_le_coe_iff] at hp ⊢
    rw [show φ (e x) = _ from agree x,show dist (e a) (e x) = _ from (cone_embedding_isometry hl).dist_eq a x]
    exact hp.trans (add_le_add (dominate z) (div_le_div_of_nonneg_right
      ((sq_le_sq₀ dist_nonneg dist_nonneg).mpr hd) (by linarith only [hτ])))
  obtain ⟨x,y,hne,hx,hy⟩ := (triangle_energy_properties ho hs).2.2 τ hτ
  dsimp only
  rw [← ha]
  exact ⟨e x,e y,(cone_embedding_isometry hl).injective.ne hne,step x hx,step y hy⟩

/-- In particular, the triangle of Taylor's link has the specified energy at
the actual Taylor angle arccos(−1/3). -/
noncomputable abbrev taylorTriangleEnergy := triangleEnergy taylorAngle_bounds.1 taylorAngle_bounds.2

theorem taylor_triangle_two_minimizers {τ : ℝ} (hτ : 0 < τ) :
    let a := rayPoint (↑(taylorAngle/2) : AddCircle (3*taylorAngle))
      (τ*(cycleBook taylorAngle_bounds.1 taylorAngle_bounds.2).epsilon)
    ∃ x y, x ≠ y ∧ IsMMStep (fun z ↦ (taylorTriangleEnergy z : EReal)) τ a x ∧
      IsMMStep (fun z ↦ (taylorTriangleEnergy z : EReal)) τ a y :=
  (triangle_energy_properties taylorAngle_bounds.1 taylorAngle_bounds.2).2.2 τ hτ

end TetrahedralCycle
end CurvatureSign.GraphCone
