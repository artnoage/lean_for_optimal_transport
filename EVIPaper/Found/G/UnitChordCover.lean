module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.Geometry
public import EVIPaper.Found.G.Transfer
public import EVIPaper.Found.G.UnitChordParameters

/-! codex. Equal-radius chord lifts of a given base geodesic and the inclusion of
geodesic covers obtained by rescaling the chord through a given unit observer. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Sec2 Sec3 Sec5 Set Real

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- Lift a given base geodesic along the planar chord with both endpoint radii equal to r. -/
noncomputable def lift (K : MetricCone P C) (σ : ℝ → P) (r s : ℝ) : C :=
  sectorMap K σ (seg (polar 0 r) (polar (dist (σ 0) (σ 1)) r) s)

theorem isGeodesicBetween_lift_equal (K : MetricCone P C) {σ : ℝ → P}
    (hσ : IsGeodesic σ) (hL : 0 < dist (σ 0) (σ 1)) (hπ : dist (σ 0) (σ 1) < π)
    {r : ℝ} (hr : 0 < r) :
    IsGeodesicBetween (lift K σ r) (K.scale r (σ 0)) (K.scale r (σ 1)) :=
  Sec3.isGeodesicBetween_lift K (IsGeodesicBetween.of_isGeodesic hσ) hL hπ hr hr

private theorem smul_polar (q a r : ℝ) : q • polar a r = polar a (q * r) := by
  apply Complex.ext <;> simp [polar, mul_assoc]

private theorem smul_seg (q : ℝ) (a b : ℂ) (u : ℝ) :
    q • seg a b u = seg (q • a) (q • b) u := by
  simp only [seg, smul_add, smul_comm q]

/-- If the unscaled chord meets a ray at radius ρ, the chord with both endpoint radii
scaled by 1/ρ passes through the unit point of that ray. -/
theorem scaled_chord_point {L θ u ρ : ℝ} (hρ : 0 < ρ)
    (h : seg (polar 0 1) (polar L 1) u = polar θ ρ) :
    seg (polar 0 ρ⁻¹) (polar L ρ⁻¹) u = polar θ 1 := by
  simpa only [smul_seg, smul_polar, mul_one, inv_mul_cancel₀ hρ.ne'] using
    congrArg (fun z : ℂ ↦ ρ⁻¹ • z) h

/-- On a base of diameter at most π/2, a unit point on a base geodesic can be reached
by a cone geodesic whose two endpoint radii have square between one and two. -/
theorem unit_mem_geodCover_of_endpoint_radii {P C : Type*} [MetricSpace P] [PseudoMetricSpace C]
    (K : MetricCone P C) (hdiam : BaseDiamLeHalfPi P) {A : Set P} {B : Set C}
    (hband : ∀ ν ∈ A, ∀ r : ℝ, 1 ≤ r → r ^ 2 ≤ 2 → K.scale r ν ∈ B)
    {w : P} (hw : w ∈ geodCover A) : K.scale 1 w ∈ geodCover B := by
  obtain ⟨σ, hσ, h₀, h₁, t, ht, rfl⟩ := hw
  let L := dist (σ 0) (σ 1)
  have hhalf : L ≤ π / 2 := hdiam _ _
  rcases (dist_nonneg (x := σ 0) (y := σ 1)).eq_or_lt with hzero | hpos
  · have he : σ 0 = σ t := dist_eq_zero.mp (by rw [hσ.dist_zero_left ht, ← hzero, mul_zero])
    exact subset_geodCover B (hband _ (he ▸ h₀) 1 le_rfl (by norm_num))
  have hπ : L < π := by linarith only [hhalf, pi_pos]
  have hpos' : 0 < L := hpos
  have hθ : t * L ∈ Icc (0 : ℝ) L :=
    ⟨mul_nonneg ht.1 hpos'.le, mul_le_of_le_one_left hpos'.le ht.2⟩
  obtain ⟨u, hu, ρ, hrlo, hrhi, hchord⟩ := chord_point hpos' hπ hθ
  have hr : 0 < ρ := (cos_half_pos hpos'.le hπ).trans_le hrlo
  have hcos : cos (π / 4) ≤ cos (L / 2) :=
    cos_le_cos_of_nonneg_of_le_pi (half_pos hpos').le (by linarith only [pi_pos])
      (by linarith only [hhalf])
  have hsq : ρ⁻¹ ^ 2 ≤ 2 := by
    rw [inv_pow, ← one_div, div_le_iff₀ (sq_pos_of_pos hr)]
    rw [cos_pi_div_four] at hcos
    have hl : √2 / 2 ≤ ρ := hcos.trans hrlo
    have hh := sq_le_sq₀ (by positivity : 0 ≤ √2 / 2) hr.le |>.mpr hl
    nlinarith only [hh, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hh := isGeodesicBetween_lift_equal K hσ hpos' hπ (inv_pos.mpr hr)
  have hev : lift K σ ρ⁻¹ u = K.scale 1 (σ t) := by
    change sectorMap K σ (seg (polar 0 ρ⁻¹) (polar L ρ⁻¹) u) = _
    rw [scaled_chord_point hr hchord, sectorMap_polar K rfl hπ.le zero_lt_one hθ,
      mul_div_cancel_right₀ t hpos'.ne']
  rw [← hev]
  exact mem_geodCover hh.1 (hh.2.1 ▸ hband _ h₀ _ ((one_le_inv₀ hr).mpr hrhi) hsq)
    (hh.2.2 ▸ hband _ h₁ _ ((one_le_inv₀ hr).mpr hrhi) hsq) hu

end EVIPaper.UnitChord
