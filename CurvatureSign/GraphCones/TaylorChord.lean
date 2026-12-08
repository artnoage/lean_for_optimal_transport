module

public import CurvatureSign.GraphCones.TaylorProfile
public import EVIPaper.Found.G.GeodesicCriterion

/-!
# Midpoints on the triangular cycle, inside its extension, and at the apex

The retraction preserves the speed of a chord with both endpoints on the
cycle. At the apex, the positive radii of a nonconstant symmetric chord
are equal and its directions are separated by at least π.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.GraphCone.TaylorPotential

open Set Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone TetrahedralCycle

variable (E : TaylorPotential)

abbrev onCycle (p : E.Cone) := p ∈ range (coneLift (embedding E.pos))

theorem retract_embed (z : PhysicalCone (AddCircle (3*E.l))) :
    coneLift (phase E.pos) (coneLift (embedding E.pos) z) = z := by
  rcases z with ⟨_ | ⟨v,s⟩⟩
  · rfl
  · change positive (phase E.pos (embedding E.pos v),s) = positive (v,s)
    rw [phase_embedding]

theorem ray_onCycle {u : E.G.Point} (hu : u ∈ range (embedding E.pos)) {r : ℝ} (hr : 0 ≤ r) :
    E.onCycle (rayPoint u r) := by
  obtain ⟨v,rfl⟩ := hu
  exact ⟨rayPoint v r,coneLift_ray _ _ hr⟩

theorem energy_of_onCycle {p : E.Cone} (hp : E.onCycle p) :
    E.energy p = triangleEnergy E.obtuse E.short (coneLift (phase E.pos) p) := by
  obtain ⟨p,rfl⟩ := hp
  rw [E.retract_embed,E.energy_agrees]

theorem cycle_midpoint {γ : ℝ → E.Cone} (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (h₀ : E.onCycle (γ a)) (h₁ : E.onCycle (γ b))
    (hm : E.onCycle (γ ((a+b)/2))) :
    E.energy (γ ((a+b)/2)) ≤ (E.energy (γ a)+E.energy (γ b))/2 := by
  let g := fun t : ℝ ↦ γ (a+t*(b-a))
  have hg : IsGeodesicBetween g (γ a) (γ b) := (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb
  let P := coneLift (phase E.pos)
  have hd : dist (P (g 0)) (P (g 1)) = dist (g 0) (g 1) := by
    rw [hg.2.1,hg.2.2]
    obtain ⟨u,hu⟩ := h₀
    obtain ⟨v,hv⟩ := h₁
    rw [← hu,← hv]
    exact ((congrArg₂ dist (E.retract_embed u) (E.retract_embed v))).trans
      ((cone_embedding_isometry E.pos).dist_eq _ _).symm
  have hp : IsGeodesic (fun t ↦ P (g t)) := by
    apply IsGeodesic.of_dist_le
    intro s hs t ht
    rw [hd,← hg.1.dist_eq s hs t ht]
    exact coneLift_nonexpansive (vertex E.pos 0) (phase_nonexpansive E.pos) _ _
  have hc := (E.book.cycleEnergy_convex_on_chord (cycle_period E.obtuse E.short) (E.l/2) hp).2
    zero_mem_unit one_mem_unit (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hmid : g (1/2) = γ ((a+b)/2) := by change γ _ = _; congr 1; ring
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,hmid,hg.2.1,hg.2.2] at hc
  rw [E.energy_of_onCycle hm,E.energy_of_onCycle h₀,E.energy_of_onCycle h₁]
  change triangleEnergy E.obtuse E.short (P (γ ((a+b)/2))) ≤
    1/2 * triangleEnergy E.obtuse E.short (P (γ a)) + 1/2 * triangleEnergy E.obtuse E.short (P (γ b)) at hc
  linarith only [hc]

theorem apex_midpoint {γ : ℝ → E.Cone} (hγ : IsGeodesic γ) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hm : γ ((a+b)/2) = apex) :
    E.energy apex ≤ (E.energy (γ a)+E.energy (γ b))/2 := by
  let g := fun t : ℝ ↦ γ (a+t*(b-a))
  have hg : IsGeodesicBetween g (γ a) (γ b) := (IsGeodesicBetween.of_isGeodesic hγ).restrict ha hb
  have he : g (1/2) = apex := by change γ _ = _; rwa [show a+1/2*(b-a)=(a+b)/2 by ring]
  have half : (1/2:ℝ) ∈ Icc 0 1 := by constructor <;> norm_num
  have hx := hg.1.dist_zero_left half
  have hy := hg.1.dist_one_right half
  rw [hg.2.1,hg.2.2,he,dist_apex_right] at hx
  rw [hg.2.1,hg.2.2,he,dist_apex_left] at hy
  have hr : radius (γ b) = radius (γ a) := by linarith only [hx,hy]
  rcases (radius_nonneg (γ a)).eq_or_lt with hz | hpos
  · rw [(radius_eq_zero_iff _).mp (hr.trans hz.symm),(radius_eq_zero_iff _).mp hz.symm]
    linarith
  let o := vertex E.pos 0
  let u := baseWithDefault o (γ a)
  let v := baseWithDefault o (γ b)
  have hop : π ≤ dist u v := by
    by_contra! h
    have hc := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ dist u v from dist_nonneg) le_rfl h
    rw [cos_pi] at hc
    have hs := dist_sq_baseWithDefault o (γ a) (γ b)
    change _ = _ - _ * cos (min (dist u v) π) at hs
    rw [min_eq_left h.le,hr,show dist (γ a) (γ b) = 2*radius (γ a) by linarith only [hx]] at hs
    nlinarith only [hs,mul_pos (sq_pos_of_pos hpos) (show 0 < 1+cos (dist u v) by linarith only [hc])]
  have energyAt (p : E.Cone) : E.energy p = radius p * E.profile (baseWithDefault o p) := by
    exact (congrArg E.energy (rayPoint_coords o p)).symm.trans (homogeneousExtension_ray _ _ (radius_nonneg p))
  rw [energyAt (γ a),energyAt (γ b),hr]
  change 0 ≤ (radius (γ a)*E.profile u+radius (γ a)*E.profile v)/2
  linarith only [mul_nonneg hpos.le (E.opposite_sum hop)]

theorem energy_chart_added (e : TetrahedralEdge) (he : e.val.2 = 3) {z : ℂ} (hz : z ∈ closedSector E.l) :
    E.energy ((E.G.linkEdge e).chart z) = E.g e.val.1*z.re+E.slope e.val.1*z.im := by
  have ha := arg_mem_of_mem_closedSector E.pos hz
  change homogeneousExtension E.profile (rayPoint (E.G.site e z.arg) ‖z‖) = _
  rw [homogeneousExtension_ray _ _ (norm_nonneg _), E.profile_site e ha,ite_eq_left he,addedValue]
  linear_combination E.g e.val.1 * Complex.norm_mul_cos_arg z + E.slope e.val.1 * Complex.norm_mul_sin_arg z

theorem convex_added (e : TetrahedralEdge) (he : e.val.2 = 3) :
    ConvexOn ℝ (closedSector E.l) (fun z ↦ E.energy ((E.G.linkEdge e).chart z)) := by
  refine ⟨convex_closedSector _,?_⟩
  intro x hx y hy a b ha hb hab
  dsimp only
  rw [E.energy_chart_added e he ((convex_closedSector E.l) hx hy ha hb hab),
    E.energy_chart_added e he hx,E.energy_chart_added e he hy]
  simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  exact le_of_eq (by ring)

end CurvatureSign.GraphCone.TaylorPotential
