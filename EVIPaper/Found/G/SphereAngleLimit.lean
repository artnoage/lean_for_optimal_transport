module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.SphereAngleChord
import Mathlib.Tactic

/-! codex. The joint positive-filter comparison for upper angles of unit chords.
A forward parameter tending to zero suffices; no nonlinear filter-map equality
or iterated limit is assumed. -/

@[expose] public section

namespace EVIPaper.SphereAngle

open Sec2 Sec3 Sec5 UnitChord Real Set Filter
open scoped Topology

theorem parameter_zero {L : ℝ} (hL : 0 < L) (hπ : L < π) : parameter L 0 = 0 := by
  have h := parameter_div_radius hL hπ zero_mem_unit
  simp only [zero_mul, sin_zero, zero_div] at h
  exact (div_eq_zero_iff.mp h).resolve_right (radius_pos hL.le hπ zero_mem_unit).ne'

theorem parameter_tendsto_nhdsGT {L : ℝ} (hL : 0 < L) (hπ : L < π) :
    Tendsto (parameter L) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  have hθ : ContinuousAt (angle L) 0 := by unfold angle; fun_prop
  have ht := (continuousAt_tan.mpr (cos_angle_pos hL.le hπ zero_mem_unit).ne').comp hθ
  have hc : ContinuousAt (parameter L) 0 := continuousAt_const.add (ht.div_const _)
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa only [parameter_zero hL hπ] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have hI : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT zero_lt_one
    exact hI.mono (fun _ hs ↦ parameter_pos hL hπ hs)

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- Eventual comparison of two actual Θ products along a joint positive-time
pullback transfers to their liminf products. Only forward convergence is needed. -/
theorem upProd_le_affine_of_theta_pullback {γ η : ℝ → P} {ξ ζ : ℝ → C}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    (hξ : IsGeodesic ξ) (hζ : IsGeodesic ζ) (h0' : ξ 0 = ζ 0)
    {p q : ℝ → ℝ} (hp : Tendsto p (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (hq : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ))) {A B : ℝ} (hB : 0 < B)
    (hpoint : ∀ᶠ u : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      Theta ξ ζ (p u.1) (q u.2) ≤ A + B * Theta γ η u.1 u.2) :
    upProd ξ ζ ≤ A + B * upProd γ η := by
  by_contra hn
  have hlt : A + B * upProd γ η < upProd ξ ζ := lt_of_not_ge hn
  let c := (A + B * upProd γ η + upProd ξ ζ) / 2
  have hc : c < upProd ξ ζ := by dsimp [c]; linarith only [hlt]
  have he := (hp.prodMap hq).eventually
    (eventually_lt_of_lt_liminf hc (isBoundedUnder_Theta_ge hξ hζ h0'))
  have hl : ∀ᶠ u : ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
      (c - A) / B ≤ Theta γ η u.1 u.2 := by
    filter_upwards [he, hpoint] with u hu hv
    change c < Theta ξ ζ (p u.1) (q u.2) at hu
    rw [div_le_iff₀ hB]
    linarith only [hu, hv]
  have hh : (c - A) / B ≤ upProd γ η :=
    le_liminf_of_le (isBoundedUnder_Theta_le hγ hη h0).isCoboundedUnder_ge hl
  rw [div_le_iff₀ hB] at hh
  dsimp [c] at hh
  linarith only [hlt, hh]

/-- The cone upper product is bounded by the constant-coefficient affine
expression in the base upper product. Both lower limits use the joint filter. -/
theorem upProd_lift_le (K : MetricCone P C) {γ η : ℝ → P}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    (hL : 0 < dist (γ 0) (γ 1)) (hM : 0 < dist (η 0) (η 1))
    (hπ : dist (γ 0) (γ 1) + dist (η 0) (η 1) < π) :
    let L := dist (γ 0) (γ 1)
    let M := dist (η 0) (η 1)
    upProd (lift K γ 1) (lift K η 1) ≤
      (1 - cos L) * (1 - cos M) + sin L * sin M / (L * M) * upProd γ η := by
  intro L M
  have hLπ : L < π := by dsimp [L]; linarith only [hπ, hM]
  have hMπ : M < π := by dsimp [M]; linarith only [hπ, hL]
  have hhγ := isGeodesicBetween_lift_equal K hγ hL hLπ zero_lt_one
  have hhη := isGeodesicBetween_lift_equal K hη hM hMπ zero_lt_one
  apply upProd_le_affine_of_theta_pullback hγ hη h0 hhγ.1 hhη.1
    (by rw [hhγ.2.1, hhη.2.1, h0])
    (parameter_tendsto_nhdsGT hL hLπ) (parameter_tendsto_nhdsGT hM hMπ)
    (div_pos (mul_pos (sin_pos_of_pos_of_lt_pi hL hLπ)
      (sin_pos_of_pos_of_lt_pi hM hMπ)) (mul_pos hL hM))
  exact eventually_dbl_mem.mono (fun _ hu ↦ theta_lift_parameter_le K hγ hη h0 hL hM hπ hu.1 hu.2)

/-- Exact normalized-angle comparison for two unit-radius chord lifts. -/
theorem cos_upAngle_lift_le (K : MetricCone P C) {γ η : ℝ → P}
    (hγ : IsGeodesic γ) (hη : IsGeodesic η) (h0 : γ 0 = η 0)
    (hL : 0 < dist (γ 0) (γ 1)) (hM : 0 < dist (η 0) (η 1))
    (hπ : dist (γ 0) (γ 1) + dist (η 0) (η 1) < π) :
    let L := dist (γ 0) (γ 1)
    let M := dist (η 0) (η 1)
    cos (upAngle (lift K γ 1) (lift K η 1)) ≤
      sin (L / 2) * sin (M / 2) + cos (L / 2) * cos (M / 2) * cos (upAngle γ η) := by
  intro L M
  have hLπ : L < π := by dsimp [L]; linarith only [hπ, hM]
  have hMπ : M < π := by dsimp [M]; linarith only [hπ, hL]
  have hsL := sin_half_pos hL hLπ
  have hsM := sin_half_pos hM hMπ
  have hhγ := isGeodesicBetween_lift_equal K hγ hL hLπ zero_lt_one
  have hhη := isGeodesicBetween_lift_equal K hη hM hMπ zero_lt_one
  have hdγ : dist (lift K γ 1 0) (lift K γ 1 1) = 2 * sin (L / 2) := by
    rw [hhγ.2.1, hhγ.2.2, K.dist_unit_eq_two_sin]
  have hdη : dist (lift K η 1 0) (lift K η 1 1) = 2 * sin (M / 2) := by
    rw [hhη.2.1, hhη.2.2, K.dist_unit_eq_two_sin]
  have hzero : lift K γ 1 0 = lift K η 1 0 := by rw [hhγ.2.1, hhη.2.1, h0]
  have hcone := upProd_eq_cos_upAngle hhγ.1 hhη.1 hzero
    (by rw [hdγ]; positivity) (by rw [hdη]; positivity)
  rw [hdγ, hdη] at hcone
  have hc := upProd_lift_le K hγ hη h0 hL hM hπ
  rw [hcone, upProd_eq_cos_upAngle hγ hη h0 hL hM] at hc
  have hr (z : ℝ) : sin L * sin M / (L * M) * (L * M * z) = sin L * sin M * z := by
    field_simp [show L ≠ 0 from hL.ne', show M ≠ 0 from hM.ne']
  change (2 * sin (L / 2) * (2 * sin (M / 2))) *
    cos (upAngle (lift K γ 1) (lift K η 1)) ≤
      (1 - cos L) * (1 - cos M) + sin L * sin M / (L * M) *
        (L * M * cos (upAngle γ η)) at hc
  rw [hr] at hc
  have hs (x : ℝ) : sin x = 2 * sin (x / 2) * cos (x / 2) := by
    calc
      sin x = sin (2 * (x / 2)) := by congr 1; ring
      _ = _ := sin_two_mul _
  have hcos (x : ℝ) : 1 - cos x = 2 * sin (x / 2) ^ 2 := by
    have h := cos_two_mul (x / 2)
    have he : 2 * (x / 2) = x := by ring
    rw [he, cos_sq'] at h
    linarith only [h]
  rw [hcos L, hcos M, hs L, hs M] at hc
  apply le_of_mul_le_mul_left (a := 4 * sin (L / 2) * sin (M / 2)) _ (by positivity)
  nlinarith only [hc]

end EVIPaper.SphereAngle
