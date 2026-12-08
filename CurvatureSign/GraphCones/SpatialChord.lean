module

public import CurvatureSign.GraphCones.PageChord
public import EVIPaper.Sec3.SphericalConvexityScalar

/-!
# The spatial curvature bounds on arbitrary graph-cone chords

Local midpoint inequalities suffice. At a positive vertex radial projection averages exactly
at a midpoint and the inward correction pays the transverse cost. At the apex both convex
quantities have a global minimum. At a regular point the ambient chord develops straight.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone

open Set Real Filter Topology EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone

variable {Γ : Type*} [MetricSpace Γ]

private theorem page_midpoint (E : LinkEdge Γ) (hπ : E.length ≤ π) {γ : ℝ → PhysicalCone Γ}
    (hγ : IsGeodesic γ) (h₀ : E.inPage (γ 0)) (h₁ : E.inPage (γ 1)) (hm : E.inPage (γ (1 / 2)))
    {f : PhysicalCone Γ → ℝ} (hf : ConvexOn ℝ (closedSector E.length) (fun z ↦ f (E.chart z))) :
    f (γ (1 / 2)) ≤ (f (γ 0) + f (γ 1)) / 2 := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  obtain ⟨h0, e0, _⟩ := E.planar_spec hπ h₀
  obtain ⟨h1, e1, _⟩ := E.planar_spec hπ h₁
  have h := hf.2 h0 h1 hhalf.1 hhalf.1 (by norm_num)
  have he := E.planar_on_chord hπ hγ hhalf h₀ h₁ hm
  simp only [seg, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at he
  change f (E.chart ((1 / 2 : ℝ) • _ + (1 / 2 : ℝ) • _)) ≤ _ at h
  rw [← he, (E.planar_spec hπ hm).2.1] at h
  simp only [e0, e1, smul_eq_mul] at h
  linarith only [h]

theorem chord_neighbors {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ)
    {x : ℝ} (hx : x ∈ Icc 0 1) {P : PhysicalCone Γ → Prop} (hp : ∀ᶠ p in 𝓝 (γ x), P p) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, x - h ∈ Icc (0 : ℝ) 1 → x + h ∈ Icc (0 : ℝ) 1 →
      P (γ (x - h)) ∧ P (γ (x + h)) := by
  have h := (hγ.continuousOn).continuousWithinAt hx
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.mp
    (show γ ⁻¹' {p | P p} ∈ 𝓝[Icc 0 1] x from h hp)
  refine ⟨δ, hδ, fun h hh ha hb ↦ ⟨hsub ⟨?_, ha⟩, hsub ⟨?_, hb⟩⟩⟩
  · simpa only [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hh.1] using! hh.2
  · simpa only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hh.1] using! hh.2

namespace FiniteMetricLink

variable (G : FiniteMetricLink Γ)

/-- Convexity on one closed page gives local midpoint convexity on an ambient
chord at every positive point above the interior of that edge. -/
theorem midpoint_near_interior (i : G.Edge) (hπ : (G.edge i).length ≤ π)
    {f : PhysicalCone Γ → ℝ} (hf : ConvexOn ℝ (closedSector (G.edge i).length) (fun z ↦ f ((G.edge i).chart z)))
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Icc 0 1)
    (q : Γ × Ioi (0 : ℝ)) (he : γ t = positive q) (hi : q.1 ∈ (G.edge i).interiorPoints) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t-h ∈ Icc (0 : ℝ) 1 → t+h ∈ Icc (0 : ℝ) 1 →
      f (γ t) ≤ (f (γ (t-h)) + f (γ (t+h))) / 2 := by
  have hs := G.eventually_inPage i q hi
  rw [← he] at hs
  obtain ⟨δ, hδ, hne⟩ := chord_neighbors hγ ht hs
  refine ⟨δ, hδ, fun h hh ha hb ↦ ?_⟩
  let g := fun x : ℝ ↦ γ ((t-h) + x * ((t+h) - (t-h)))
  have hg : IsGeodesicBetween g (γ (t-h)) (γ (t+h)) :=
    (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb
  have hm : g (1/2) = γ t := by
    change γ _ = _
    congr 1
    ring
  obtain ⟨h₀, h₁⟩ := hne h hh ha hb
  have hmid : (G.edge i).inPage (g (1/2)) := by rw [hm, he]; exact (G.edge i).interior_subset hi
  simpa only [hm, hg.2.1, hg.2.2] using
    page_midpoint (G.edge i) hπ hg.1 (hg.2.1 ▸ h₀) (hg.2.2 ▸ h₁) hmid hf

theorem continuous_incoming (hshort : ∀ i, (G.edge i).length < π) (w : PhysicalCone Γ) :
    Continuous (G.incoming w) := by
  let C := (1 + π) * G.profileBound
  have hC : 0 ≤ C := mul_nonneg (by positivity) (zero_le_one.trans G.one_le_profileBound)
  have hB : LipschitzWith ⟨C, hC⟩ G.correction :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      change |G.correction x - G.correction y| ≤ ((1 + π) * G.profileBound) * dist x y
      exact G.correction_lip hshort x y
  exact continuous_const.mul (continuous_radius.add (continuous_const.mul hB.continuous))

private theorem convexOn_reduced_page (i : G.Edge) (hπ : (G.edge i).length < π) (w : PhysicalCone Γ) :
    ConvexOn ℝ (closedSector (G.edge i).length) (fun z ↦
      G.incoming w ((G.edge i).chart z) - cosineCost w ((G.edge i).chart z)) := by
  apply ((G.concaveOn_outgoing_chart i hπ w).neg.add_const (radius w ^ 2 / 2)).congr
  intro z _
  have hr : radius ((G.edge i).chart z) = ‖z‖ := by
    rw [LinkEdge.chart, rayPoint, radius_scale (norm_nonneg _), radius_unitLift, mul_one]
  simp only [Pi.add_apply, Pi.neg_apply, outgoing, cosineCost, hr]
  ring

private theorem apex_minima (hshort : ∀ i, (G.edge i).length < π) (w p : PhysicalCone Γ) :
    G.incoming w apex ≤ G.incoming w p ∧
      G.incoming w apex - cosineCost w apex ≤ G.incoming w p - cosineCost w p := by
  have hd := dist_triangle p apex w
  rw [dist_apex_right, dist_apex_left] at hd
  have hs := (sq_le_sq₀ dist_nonneg (add_nonneg (radius_nonneg p) (radius_nonneg w))).mpr hd
  have ha : G.incoming w apex = 0 := by simp [incoming, correction, apex, radius]
  have hf : cosineCost w apex = 0 := by simp [cosineCost]
  rw [ha, hf]
  have hlo := G.incoming_lower hshort w p
  constructor
  · exact (mul_nonneg (radius_nonneg w) (radius_nonneg p)).trans hlo
  · unfold cosineCost
    linarith only [hs, hlo]

private theorem local_midpoint (hshort : ∀ i, (G.edge i).length < π) (w : PhysicalCone Γ)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t - h ∈ Icc (0 : ℝ) 1 → t + h ∈ Icc (0 : ℝ) 1 →
      G.incoming w (γ t) ≤ (G.incoming w (γ (t - h)) + G.incoming w (γ (t + h))) / 2 ∧
      G.incoming w (γ t) - cosineCost w (γ t) ≤
        ((G.incoming w (γ (t - h)) - cosineCost w (γ (t - h))) +
          (G.incoming w (γ (t + h)) - cosineCost w (γ (t + h)))) / 2 := by
  rcases he : γ t with ⟨a | q⟩
  · cases a
    refine ⟨1, one_pos, fun h _ _ _ ↦ ?_⟩
    obtain ⟨ha, ha'⟩ := G.apex_minima hshort w (γ (t - h))
    obtain ⟨hb, hb'⟩ := G.apex_minima hshort w (γ (t + h))
    change G.incoming w apex ≤ _ ∧ G.incoming w apex - cosineCost w apex ≤ _
    constructor <;> linarith only [ha, hb, ha', hb']
  change γ t = positive q at he
  rcases G.cover q.1 with hvertex | ⟨i, hi⟩
  · have hs := G.vertex_supports hshort q hvertex w
    rw [← he] at hs
    obtain ⟨δ, hδ, hne⟩ := chord_neighbors hγ ⟨ht.1.le, ht.2.le⟩ hs
    refine ⟨δ, hδ, fun h hh ha hb ↦ ?_⟩
    obtain ⟨⟨hA, hF⟩, ⟨kA, kF⟩⟩ := hne h hh ha hb
    have hrad := radialCoord_midpoint q hγ ha hb (by rwa [show (t - h + (t + h)) / 2 = t by ring])
    have htan := congrArg (fun z : ℝ ↦ radius w * (1 + G.coefficient) * z) hrad
    have hcost := congrArg (fun z : ℝ ↦ (radialCoord q.1 w + radius w * (1 + G.coefficient)) * z) hrad
    change G.incoming w (positive q) ≤ _ ∧ G.incoming w (positive q) - cosineCost w (positive q) ≤ _
    rw [G.incoming_at_vertex q hvertex, cosineCost_at_positive]
    constructor
    · linarith only [hA, kA, htan, mul_nonneg (radius_nonneg w) (normalCoord_nonneg q.1 (γ (t - h))),
        mul_nonneg (radius_nonneg w) (normalCoord_nonneg q.1 (γ (t + h)))]
    · linarith only [hF, kF, hcost]
  · let E := G.edge i
    have hs := G.eventually_inPage i q hi
    rw [← he] at hs
    obtain ⟨δ, hδ, hne⟩ := chord_neighbors hγ ⟨ht.1.le, ht.2.le⟩ hs
    refine ⟨δ, hδ, fun h hh ha hb ↦ ?_⟩
    let g := fun x : ℝ ↦ γ ((t - h) + x * ((t + h) - (t - h)))
    have hg : IsGeodesicBetween g (γ (t - h)) (γ (t + h)) :=
      (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb
    have hm : g (1 / 2) = positive q := by
      change γ _ = _
      rwa [show t - h + 1 / 2 * (t + h - (t - h)) = t by ring]
    obtain ⟨h₀, h₁⟩ := hne h hh ha hb
    rw [← hg.2.1] at h₀
    rw [← hg.2.2] at h₁
    have hmid : E.inPage (g (1 / 2)) := by rw [hm]; exact E.interior_subset hi
    have hA := page_midpoint E (hshort i).le hg.1 h₀ h₁ hmid (G.convexOn_incoming_chart i (hshort i) w)
    have hF := page_midpoint E (hshort i).le hg.1 h₀ h₁ hmid
      (f := fun p ↦ G.incoming w p - cosineCost w p) (G.convexOn_reduced_page i (hshort i) w)
    simpa only [hm, hg.2.1, hg.2.2, positive] using And.intro hA hF

/-- (H) on every ambient chord, including all positive vertex crossings and interior
apex crossings. The constants are zero for the incoming and one for the outgoing part. -/
theorem curvature_on_chord (hshort : ∀ i, (G.edge i).length < π) (w : PhysicalCone Γ)
    {γ : ℝ → PhysicalCone Γ} (hγ : IsGeodesic γ) :
    ConvexOn ℝ (Icc 0 1) (fun t ↦ G.incoming w (γ t)) ∧
    ConcaveOn ℝ (Icc 0 1) (fun t ↦ G.outgoing w (γ t) - chordQuadratic 1 γ * t ^ 2) := by
  have hA := (G.continuous_incoming hshort w).comp_continuousOn hγ.continuousOn
  have hcost : Continuous (cosineCost w : PhysicalCone Γ → ℝ) :=
    (((continuous_id.dist continuous_const).pow 2).sub (continuous_radius.pow 2) |>.sub continuous_const).div_const 2
  have hr : ConvexOn ℝ (Icc 0 1) (fun t ↦ G.incoming w (γ t) - cosineCost w (γ t)) := by
    apply SHKCharacterisation.convexOn_Icc_of_local_midpoint (hA.sub (hcost.comp_continuousOn hγ.continuousOn))
    intro t ht
    obtain ⟨δ, hδ, h⟩ := G.local_midpoint hshort w hγ ht
    exact ⟨δ, hδ, fun s hs ha hb ↦ (h s hs ha hb).2⟩
  constructor
  · apply SHKCharacterisation.convexOn_Icc_of_local_midpoint hA
    intro t ht
    obtain ⟨δ, hδ, h⟩ := G.local_midpoint hshort w hγ ht
    exact ⟨δ, hδ, fun s hs ha hb ↦ (h s hs ha hb).1⟩
  · let c := (radius (γ 0) ^ 2 + radius w ^ 2) / 2
    let d := (radius (γ 1) ^ 2 - radius (γ 0) ^ 2 - dist (γ 0) (γ 1) ^ 2) / 2
    have haff : ConcaveOn ℝ (Icc 0 1) (fun t : ℝ ↦ c + d * t) := by
      refine ⟨convex_Icc _ _, ?_⟩
      intro x _ y _ a b _ _ h
      simp only [smul_eq_mul]
      exact le_of_eq (by linear_combination c * h)
    apply (hr.neg.add haff).congr
    intro t ht
    simp only [Pi.add_apply, Pi.neg_apply, outgoing, cosineCost, chordQuadratic, c, d]
    linear_combination -(radius_sq_on_segment hγ ht) / 2

/-- Every ambient chord in a bounded apex ball carries the paper's full one-arm data,
with a common choice of Lipschitz constant for every observer and every chord. -/
theorem spatialChord_ball (hshort : ∀ i, (G.edge i).length < π) {R : ℝ} (hR : 0 ≤ R) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (w : PhysicalCone Γ) (γ : ℝ → PhysicalCone Γ), IsGeodesic γ →
      radius w ≤ R → radius (γ 0) ≤ R → radius (γ 1) ≤ R →
      SpatialChord w (G.incoming w) (G.outgoing w) L 0 1 γ := by
  obtain ⟨L, hL, hlip⟩ := G.split_lip_chord hshort hR
  refine ⟨L, hL, ?_⟩
  intro w γ hγ hw h₀ h₁
  obtain ⟨ha, hg⟩ := G.curvature_on_chord hshort w hγ
  refine ⟨fun _ _ ↦ ?_, hlip w γ hγ hw h₀ h₁, ?_, hg⟩
  · unfold MetricFlows.Fsq outgoing
    ring
  · simpa only [chordQuadratic, zero_div, zero_mul, add_zero] using ha

end FiniteMetricLink

end CurvatureSign.GraphCone
