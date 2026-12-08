module

public import CurvatureSign.GraphCones.TaylorVertex

/-!
# Convexity of the high fourth-vertex extension on every ambient chord

On a symmetric chord through a positive vertex ray the radial coordinates
average exactly and the two unsigned normal coordinates agree. These two
identities convert the one-sided angular estimates into midpoint convexity.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

theorem energy_coords (o : E.G.Point) (p : E.Cone) :
    E.energy p = radius p * E.profile (baseWithDefault o p) :=
  (congrArg E.energy (rayPoint_coords o p)).symm.trans (homogeneousExtension_ray _ _ (radius_nonneg p))

private theorem old_supports {i : Fin 4} (hi : i ≠ 3) (p : E.Cone)
    (hd : dist (vertex E.pos i) (baseWithDefault (vertex E.pos i) p) < E.l) :
    let v := vertex E.pos i
    E.g i*radialCoord v p-E.slope i*normalCoord v p ≤ E.energy p ∧
      (E.onCycle p ∨ E.g i*radialCoord v p+E.slope i*normalCoord v p = E.energy p) := by
  let v := vertex E.pos i
  let u := baseWithDefault v p
  have hang : rayAngle v p = dist v u := min_eq_left (hd.le.trans E.lt_pi.le)
  have h := mul_le_mul_of_nonneg_left (E.lower_support i u hd.le) (radius_nonneg p)
  change E.g i*radialCoord v p-E.slope i*normalCoord v p ≤ E.energy p ∧
    (E.onCycle p ∨ E.g i*radialCoord v p+E.slope i*normalCoord v p = E.energy p)
  rw [E.energy_coords v p]
  simp only [radialCoord,normalCoord,hang]
  constructor
  · linarith only [h]
  obtain ho | he := E.at_old_vertex hi u hd
  · exact Or.inl (rayPoint_coords v p ▸ E.ray_onCycle ho (radius_nonneg p))
  · exact Or.inr (by linear_combination -(radius p)*he)

private theorem fourth_supports (p : E.Cone)
    (hd : dist (vertex E.pos 3) (baseWithDefault (vertex E.pos 3) p) < E.l) :
    E.H*radialCoord (vertex E.pos 3) p ≤ E.energy p := by
  let v := vertex E.pos 3
  let u := baseWithDefault v p
  have hang : rayAngle v p = dist v u := min_eq_left (hd.le.trans E.lt_pi.le)
  have h := mul_le_mul_of_nonneg_left (E.at_fourth_vertex u hd) (radius_nonneg p)
  rw [E.energy_coords v p,radialCoord,hang]
  linarith only [h]

private theorem onCycle_of_page {e : TetrahedralEdge} (he : e.val.2 ≠ 3) {p : E.Cone}
    (hp : (E.G.linkEdge e).inPage p) : E.onCycle p := by
  let o := (E.G.linkEdge e).arc 0
  obtain ⟨s,hs,hh⟩ := hp
  have hu : baseWithDefault o p ∈ range (embedding E.pos) := hh ▸ E.old_site_mem he hs
  exact rayPoint_coords o p ▸ E.ray_onCycle hu (radius_nonneg p)

theorem energy_convex_on_chord {γ : ℝ → E.Cone} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ E.energy (γ t)) := by
  obtain ⟨L,hL,hlip⟩ := E.energy_lipschitz
  have hc : LipschitzWith ⟨L,hL⟩ E.energy := LipschitzWith.of_dist_le_mul hlip
  apply SHKCharacterisation.convexOn_Icc_of_local_midpoint (hc.continuous.comp_continuousOn hγ.continuousOn)
  intro t ht
  simp only [Function.comp_apply]
  have mid (h : ℝ) : (t-h+(t+h))/2=t := by ring
  rcases he : γ t with ⟨a | q⟩
  · cases a
    change γ t = apex at he
    exact ⟨1,one_pos,fun h _ ha hb ↦ E.apex_midpoint hγ ha hb (by rwa [mid h])⟩
  change γ t = positive q at he
  let G := E.G.finiteMetricLink
  rcases G.cover q.1 with ⟨i,hi⟩ | ⟨e,he'⟩
  · change Fin 4 at i
    change vertex E.pos i = q.1 at hi
    have near : ∀ᶠ p in 𝓝 (positive q), dist q.1 (baseWithDefault q.1 p) < E.l := by
      have h := (continuousAt_base_positive q.1 q).tendsto (Metric.ball_mem_nhds q.1 E.pos)
      change ∀ᶠ p in 𝓝 (positive q), dist (baseWithDefault q.1 p) q.1 < E.l at h
      simpa only [dist_comm q.1] using h
    rw [← he,← hi] at near
    obtain ⟨δ,hδ,neighbors⟩ := chord_neighbors hγ (Ioo_subset_Icc_self ht) near
    refine ⟨δ,hδ,fun h hh ha hb ↦ ?_⟩
    obtain ⟨h₀,h₁⟩ := neighbors h hh ha hb
    have hm : γ ((t-h+(t+h))/2) = positive q := by rwa [mid h]
    have hr := radialCoord_midpoint q hγ ha hb hm
    have hn := normalCoord_midpoint q hγ ha hb hm
    rw [← hi] at hr hn
    by_cases h3 : i = 3
    · subst i
      have hv : E.energy (positive q) = q.2.val*E.H := by
        change q.2.val*E.profile q.1 = _
        rw [← hi]
        change q.2.val*E.vertexValue 3 = _
        simp [vertexValue]
      change E.energy (positive q) ≤ _
      rw [hv]
      linarith only [E.fourth_supports _ h₀,E.fourth_supports _ h₁,congrArg (E.H * ·) hr]
    · have hv : E.energy (positive q) = q.2.val*E.g i := by
        change q.2.val*E.profile q.1 = _
        rw [← hi]
        change q.2.val*E.vertexValue i = _
        simp [vertexValue,h3]
      obtain ⟨lo₀,ho₀ | hi₀⟩ := E.old_supports h3 _ h₀
      · obtain ⟨_,ho₁ | hi₁⟩ := E.old_supports h3 _ h₁
        · have hold : E.onCycle (positive q) := by
            rw [← rayPoint_coords q.1 (positive q)]
            apply E.ray_onCycle _ (radius_nonneg _)
            change q.1 ∈ _
            rw [← hi]
            exact E.old_vertex_mem h3
          simpa only [mid h,he,positive] using E.cycle_midpoint hγ ha hb ho₀ ho₁ (hm ▸ hold)
        · change E.energy (positive q) ≤ _
          rw [hv]
          linarith only [lo₀,hi₁,congrArg (E.g i * ·) hr,congrArg (E.slope i * ·) hn]
      · have lo₁ := (E.old_supports h3 _ h₁).1
        change E.energy (positive q) ≤ _
        rw [hv]
        linarith only [hi₀,lo₁,congrArg (E.g i * ·) hr,congrArg (E.slope i * ·) hn]
  · change TetrahedralEdge at e
    by_cases h3 : e.val.2 = 3
    · simpa only [he,positive] using G.midpoint_near_interior e E.lt_pi.le (E.convex_added e h3)
        hγ (Ioo_subset_Icc_self ht) q he he'
    · have near := G.eventually_inPage e q he'
      rw [← he] at near
      obtain ⟨δ,hδ,neighbors⟩ := chord_neighbors hγ (Ioo_subset_Icc_self ht) near
      refine ⟨δ,hδ,fun h hh ha hb ↦ ?_⟩
      obtain ⟨h₀,h₁⟩ := neighbors h hh ha hb
      have hm : E.onCycle (positive q) := E.onCycle_of_page h3 ((G.edge e).interior_subset he')
      simpa only [mid h,he,positive] using E.cycle_midpoint hγ ha hb (E.onCycle_of_page h3 h₀)
        (E.onCycle_of_page h3 h₁) (by rwa [mid h,he])

/-- The high-valued energy on the whole cone at Taylor's actual edge angle. -/
theorem taylor_energy_properties :
    (∃ L ≥ 0, ∀ x y, |taylor.energy x-taylor.energy y| ≤ L*dist x y) ∧
    (∀ γ, IsGeodesic γ → ConvexOn ℝ (Icc 0 1) (fun t ↦ taylor.energy (γ t))) ∧
    ∀ τ > 0, let a := rayPoint (midpoint taylor.pos) (τ*taylor.book.epsilon)
      ∃ x y, x ≠ y ∧ IsMMStep (fun z ↦ (taylor.energy z : EReal)) τ a x ∧
        IsMMStep (fun z ↦ (taylor.energy z : EReal)) τ a y :=
  ⟨taylor.energy_lipschitz,fun _ hγ ↦ taylor.energy_convex_on_chord hγ,fun _ hτ ↦ taylor.two_minimizers hτ⟩

end CurvatureSign.GraphCone.TaylorPotential
