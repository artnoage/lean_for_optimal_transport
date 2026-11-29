module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.UnitChordPerspective
public import EVIPaper.Found.G.UnitChordCorrection
public import EVIPaper.Found.G.UnitChordObserverProfile
public import EVIPaper.Found.G.ObserverAngleComposition

/-! codex. Transfer of an observer semiconcavity estimate on the Euclidean cone
to squared distance on its base, with an explicit diameter-dependent constant. -/

@[expose] public section

namespace EVIPaper.UnitChord

open Sec2 Real Set

variable {P C : Type*} [PseudoMetricSpace P] [PseudoMetricSpace C]

/-- Semiconcavity of the cosine deficit along a nonstationary base geodesic. -/
theorem concaveOn_cosine_of_cone (K : MetricCone P C) {σ : ℝ → P} (hσ : IsGeodesic σ)
    (w : P) {D k : ℝ} (hL : 0 < dist (σ 0) (σ 1)) (hLD : dist (σ 0) (σ 1) ≤ D)
    (hDπ : D < π) (hk : 0 ≤ k)
    (hc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun s ↦ coneProfile K σ w s -
      k / 2 * dist (lift K σ 1 0) (lift K σ 1 1) ^ 2 * s ^ 2)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 - cos (dist (σ t) w) -
      cosineBound D k / 2 * dist (σ 0) (σ 1) ^ 2 * t ^ 2) := by
  let L := dist (σ 0) (σ 1)
  have hπ := hLD.trans_lt hDπ
  let H := fun s ↦ coneProfile K σ w s + 2 * k * sin (L / 2) ^ 2 * (1 - s ^ 2)
  have hH : ConcaveOn ℝ (Icc (0 : ℝ) 1) H := concaveOn_compensated_profile K hσ w hL hπ hc
  have hH₀ (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ H s := by
    have hs₂ := sub_nonneg.mpr (pow_le_one₀ hs.1 hs.2 (n := 2))
    dsimp only [H, coneProfile]
    positivity
  apply ((concaveOn_perspective hL hπ hH hH₀).add
    (concaveOn_radialCorrection hL hLD hDπ hk)).congr
  intro t ht
  simp only [Pi.add_apply]
  rw [one_sub_cos_eq_profile K w hL hπ ht]
  dsimp only [H, L]
  field_simp [(radius_pos hL.le hπ ht).ne']
  ring

/-- The cone-to-base observer estimate for every supplied geodesic, including a
stationary curve and any parameter at which the observer distance vanishes. -/
theorem concaveOn_half_sq_of_cone (K : MetricCone P C) {σ : ℝ → P} (hσ : IsGeodesic σ)
    (w : P) {D k : ℝ} (hD : 0 < D) (hDπ : D < π) (hk : 0 ≤ k)
    (hLD : dist (σ 0) (σ 1) ≤ D) (hv : ∀ t ∈ Icc (0 : ℝ) 1, dist (σ t) w ≤ D)
    (hc : 0 < dist (σ 0) (σ 1) →
      ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun s ↦ coneProfile K σ w s -
        k / 2 * dist (lift K σ 1 0) (lift K σ 1 1) ^ 2 * s ^ 2)) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t ↦ 1 / 2 * dist (σ t) w ^ 2 -
      observerBound D k / 2 * dist (σ 0) (σ 1) ^ 2 * t ^ 2) := by
  rcases (dist_nonneg (x := σ 0) (y := σ 1)).eq_or_lt with hz | hL
  · apply (concaveOn_const (c := 1 / 2 * dist (σ 0) w ^ 2) (convex_Icc (0 : ℝ) 1)).congr
    intro t ht
    have he := abs_dist_sub_le (σ 0) (σ t) w
    rw [hσ.dist_zero_left ht, ← hz, mul_zero, abs_nonpos_iff, sub_eq_zero] at he
    simp [← hz, he]
  exact EVIPaper.concaveOn_half_sq_of_one_sub_cos hD hDπ (cosineBound_nonneg hD.le hDπ hk)
    hL.le (fun t ht ↦ ⟨dist_nonneg, hv t ht⟩)
    (fun _ ha _ hb ↦ abs_sub_observer_cosine_le hσ w ha hb)
    (concaveOn_cosine_of_cone K hσ w hL hLD hDπ hk (hc hL))

theorem observerBound_pos {D k : ℝ} (hD : 0 < D) (hDπ : D < π) (hk : 0 ≤ k) :
    0 < observerBound D k := by
  have hcos := cos_half_pos hD.le hDπ
  have hM : 0 < cosineBound D k := by unfold cosineBound; positivity
  exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hD (sin_pos_of_pos_of_lt_pi hD hDπ)) hM)
    (ObserverAngle.curvature_nonneg ⟨hD, hDπ⟩)

/-- At the spherical HK cutoff the transfer uses an explicit affine function of k. -/
theorem observerBound_pi_div_two (k : ℝ) :
    observerBound (π / 2) k = π / 2 * ((1 + 2 * k) / √2 + 2 * k) + 1 := by
  unfold observerBound cosineBound
  rw [show π / 2 / 2 = π / 4 by ring, sin_pi_div_four, cos_pi_div_four, cos_pi_div_two,
    sin_pi_div_two]
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
  linear_combination (4 * π * k * (√2 - 2)) * hs

end EVIPaper.UnitChord
