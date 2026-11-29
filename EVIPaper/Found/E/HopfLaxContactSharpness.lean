module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCutoffGradient
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! codex. The two-site cutoff data attain the optimal time-dependent
Lipschitz seminorm of the Hopf–Lax contact gradient on the real line. -/

@[expose] public section

namespace EVIPaper.HopfLaxCutoff

open Filter Set
open scoped NNReal Topology

private theorem deriv_le_of_lipschitzOnWith_Icc {a d : ℝ} {f : ℝ → ℝ} {K : ℝ≥0}
    (ha : 0 < a) (hd : HasDerivAt f d 0) (hK : LipschitzOnWith K f (Icc 0 a)) :
    d ≤ (K : ℝ) := by
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  have hlt : ∀ᶠ x : ℝ in 𝓝[>] 0, x < a := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha)
  filter_upwards [hpos, hlt] with x hx hxa
  rw [slope_def_field, sub_zero, div_le_iff₀ hx]
  have h := hK.dist_le_mul x ⟨hx.le, hxa.le⟩ 0 ⟨le_rfl, ha.le⟩
  rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_pos hx] at h
  exact (le_abs_self _).trans h

private theorem sine_profile_deriv_at_zero {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.sin (2 * x) / (2 * t * (1 - t))) (1 / (t * (1 - t))) 0 := by
  have htwo : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 0 := by
    convert! (hasDerivAt_id' (0 : ℝ)).const_mul (2 : ℝ) using 1
    norm_num
  have h := htwo.sin.div_const (2 * t * (1 - t))
  simp only [mul_zero, Real.cos_zero, one_mul] at h
  rwa [show 2 / (2 * t * (1 - t)) = 1 / (t * (1 - t)) by
    field_simp [ht.ne', (sub_pos.mpr ht').ne']] at h

/-- On the cutoff contact set the least Lipschitz constant is `1 / (t * (1 - t))`.
The right-hand secants along the contact segment give the lower bound at its left endpoint. -/
theorem lipschitzOnWith_contactGradient_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1) (K : ℝ≥0) :
    LipschitzOnWith K (hopfLaxContactGradient t initial) (hopfLaxContactSet t initial terminal) ↔
      1 / (t * (1 - t)) ≤ (K : ℝ) := by
  constructor
  · intro hK
    apply deriv_le_of_lipschitzOnWith_Icc Real.pi_div_two_pos (sine_profile_deriv_at_zero ht ht')
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    rw [← contactGradient_on_segment ht ht' hx, ← contactGradient_on_segment ht ht' hy]
    exact hK.dist_le_mul x (segment_subset_contactSet ht ht' hx)
      y (segment_subset_contactSet ht ht' hy)
  · intro hK
    exact (lipschitzOnWith_hopfLaxContactGradient ht ht' (fun x ↦ (endpoint_bounds x).1)
      endpoint_admissible).weaken (Real.toNNReal_le_iff_le_coe.mpr hK)

/-- For the admissible lower and upper semicontinuous endpoint data of LMS23 on `ℝ`,
`K` works uniformly at time `t` exactly when it bounds the cutoff example's seminorm. -/
theorem uniform_lipschitzOnWith_contactGradient_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (K : ℝ≥0) :
    (∀ u v : ℝ → EReal, LowerSemicontinuous u → UpperSemicontinuous v →
      (∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) → (∀ x, v x ≤ ((1 / 2 : ℝ) : EReal)) →
      v ≤ forwardHopfLax 1 u →
      LipschitzOnWith K (hopfLaxContactGradient t u) (hopfLaxContactSet t u v)) ↔
      1 / (t * (1 - t)) ≤ (K : ℝ) := by
  constructor
  · intro h
    exact (lipschitzOnWith_contactGradient_iff ht ht' K).mp
      (h initial terminal endpoint_semicontinuity.1 endpoint_semicontinuity.2
        (fun x ↦ (endpoint_bounds x).1) (fun x ↦ (endpoint_bounds x).2) endpoint_admissible)
  · intro hK u v _ _ hu _ huv
    exact (lipschitzOnWith_hopfLaxContactGradient ht ht' hu huv).weaken
      (Real.toNNReal_le_iff_le_coe.mpr hK)

/-- A uniform pointwise bound on the common gradient for admissible real-line data
must bound its value at the midpoint of the cutoff example. -/
theorem uniform_norm_contactGradient_iff {t : ℝ} (ht : 0 < t) (ht' : t < 1) (M : ℝ) :
    (∀ u v : ℝ → EReal, LowerSemicontinuous u → UpperSemicontinuous v →
      (∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) → (∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) →
      v ≤ forwardHopfLax 1 u → ∀ x ∈ hopfLaxContactSet t u v, ‖hopfLaxContactGradient t u x‖ ≤ M) ↔
      1 / (2 * t * (1 - t)) ≤ M := by
  constructor
  · intro h
    have hx : Real.pi / 4 ∈ Icc 0 (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmid := h initial terminal endpoint_semicontinuity.1 endpoint_semicontinuity.2
      (fun y ↦ (endpoint_bounds y).1) (fun y ↦ (endpoint_bounds y).2) endpoint_admissible
      (Real.pi / 4) (segment_subset_contactSet ht ht' hx)
    rwa [norm_contactGradient_at_pi_div_four ht ht'] at hmid
  · intro hM u v _ _ hu _ huv x hx
    exact (norm_hopfLaxContactGradient_le_time_bound ht ht' hu huv hx).trans hM

end EVIPaper.HopfLaxCutoff
