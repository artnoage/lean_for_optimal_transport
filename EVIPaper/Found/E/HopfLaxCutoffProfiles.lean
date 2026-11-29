module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactOrder
import Mathlib.Tactic

/-!
# Two Dirac sites at the Hopf–Lax angular cutoff

codex, 2026-11-21. In LMS23 Example 4.5 the sites at zero and π/2 give the
same explicit forward and backward potential throughout the segment at interior times.
-/

@[expose] public section

namespace EVIPaper.HopfLaxCutoff

open Real Set Filter
open scoped Topology

/-- The potential attaining the minimal allowed value at a single site. -/
noncomputable def well (z x : ℝ) : EReal :=
  if x = z then ((-1 / 2 : ℝ) : EReal) else ⊤

/-- The initial potential is −1/2 at the origin and +∞ elsewhere. -/
noncomputable def initial : ℝ → EReal := well 0

/-- The terminal potential is 1/2 at the cutoff distance π/2 and −∞ elsewhere. -/
noncomputable def terminal (x : ℝ) : EReal :=
  if x = π / 2 then ((1 / 2 : ℝ) : EReal) else ⊥

theorem endpoint_bounds (x : ℝ) :
    ((-1 / 2 : ℝ) : EReal) ≤ initial x ∧ terminal x ≤ ((1 / 2 : ℝ) : EReal) := by
  constructor
  · unfold initial well
    split <;> simp
  · unfold terminal
    split <;> simp

theorem endpoint_semicontinuity : LowerSemicontinuous initial ∧ UpperSemicontinuous terminal := by
  constructor
  · intro x b hb
    by_cases hx : x = 0
    · have h : b < ((-1 / 2 : ℝ) : EReal) := by simpa [initial, well, hx] using hb
      exact Eventually.of_forall fun y ↦ h.trans_le (endpoint_bounds y).1
    · have he : ∀ᶠ y in 𝓝 x, y ≠ 0 := isClosed_singleton.isOpen_compl.mem_nhds hx
      exact he.mono fun y hy ↦ by
        simpa only [initial, well, ite_eq_right hy, ite_eq_right hx] using hb
  · intro x b hb
    by_cases hx : x = π / 2
    · have h : ((1 / 2 : ℝ) : EReal) < b := by simpa [terminal, hx] using hb
      exact Eventually.of_forall fun y ↦ (endpoint_bounds y).2.trans_lt h
    · have he : ∀ᶠ y in 𝓝 x, y ≠ π / 2 := isClosed_singleton.isOpen_compl.mem_nhds hx
      exact he.mono fun y hy ↦ by simpa only [terminal, ite_eq_right hy, ite_eq_right hx] using hb

theorem neg_terminal_eq_well : -terminal = well (π / 2) := by
  funext y
  by_cases hy : y = π / 2 <;> simp [terminal, well, hy, neg_div]

private theorem forward_well_eq_kernel {t : ℝ} (ht : 0 < t) (z x : ℝ) :
    forwardHopfLax t (well z) x =
      hopfLaxKernel t (hopfLaxCos (dist x z)) ((-1 / 2 : ℝ) : EReal) := by
  apply le_antisymm
  · simpa [well] using forwardHopfLax_le_kernel ht (well z) x z
  · rw [forwardHopfLax_of_pos ht]
    apply le_iInf
    intro y
    by_cases hy : y = z
    · subst y
      simp [well]
    · simpa only [well, ite_eq_right hy, hopfLaxKernel_top] using
        hopfLaxKernel_le_cap ht (hopfLaxCos (dist x z)) ((-1 / 2 : ℝ) : EReal)

/-- At the critical time the well produces −∞ inside its open cutoff ball and the cap
on its boundary and exterior. -/
theorem forward_well_one (z x : ℝ) :
    forwardHopfLax 1 (well z) x =
      if dist x z < π / 2 then ⊥ else ((1 / 2 : ℝ) : EReal) := by
  rw [forward_well_eq_kernel zero_lt_one]
  split
  · next hx => exact hopfLaxKernel_critical_pos (by norm_num) (hopfLaxCos_pos dist_nonneg hx)
  · next hx =>
      rw [hopfLaxCos_of_far (le_of_not_gt hx), hopfLaxKernel_critical_zero (by norm_num), mul_one]

theorem endpoint_admissible : terminal ≤ forwardHopfLax 1 initial := by
  intro x
  by_cases hx : x = π / 2
  · subst x
    simp [terminal, initial, forward_well_one]
  · simp [terminal, hx]

/-- At every positive subcritical time the finite site gives the potential on the whole line. -/
theorem forward_well_subcritical {t : ℝ} (ht : 0 < t) (ht' : t < 1) (z x : ℝ) :
    forwardHopfLax t (well z) x =
      (((1 - t - hopfLaxCos (dist x z) ^ 2) / (2 * t * (1 - t)) : ℝ) : EReal) := by
  have hd : 1 + 2 * t * (-1 / 2) = 1 - t := by ring
  rw [forward_well_eq_kernel ht, hopfLaxKernel_regular (hd.trans_gt (sub_pos.mpr ht')), hd]
  apply congrArg (fun r : ℝ ↦ (r : EReal))
  field_simp [ht.ne', (sub_pos.mpr ht').ne']

/-- On the closed cutoff segment the two actual evolutions have the common
trigonometric profile from LMS23 Example 4.5. -/
theorem contact_profiles_on_segment {t x : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : x ∈ Icc 0 (π / 2)) :
    forwardHopfLax t initial x = (((sin x ^ 2 - t) / (2 * t * (1 - t)) : ℝ) : EReal) ∧
    backwardHopfLax (1 - t) terminal x = (((sin x ^ 2 - t) / (2 * t * (1 - t)) : ℝ) : EReal) := by
  have hc₀ : hopfLaxCos (dist x 0) = cos x := by
    simp [hopfLaxCos, abs_of_nonneg hx.1, min_eq_left hx.2]
  have hc₁ : hopfLaxCos (dist x (π / 2)) = sin x := by
    rw [hopfLaxCos, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.2), neg_sub,
      min_eq_left (sub_le_self _ hx.1), cos_pi_div_two_sub]
  constructor
  · have hn : 1 - t - cos x ^ 2 = sin x ^ 2 - t := by linarith only [sin_sq_add_cos_sq x]
    rw [initial, forward_well_subcritical ht ht', hc₀, hn]
  · rw [backwardHopfLax, neg_terminal_eq_well,
      forward_well_subcritical (sub_pos.mpr ht') (by linarith), hc₁,
      show 1 - (1 - t) = t by ring, ← EReal.coe_neg]
    apply congrArg (fun r : ℝ ↦ (r : EReal))
    ring

/-- The full segment consists of actual contact points at every interior time. -/
theorem segment_subset_contactSet {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Icc 0 (π / 2) ⊆ hopfLaxContactSet t initial terminal := by
  intro x hx
  obtain ⟨hf, hb⟩ := contact_profiles_on_segment ht ht' hx
  exact hb.trans hf.symm

end EVIPaper.HopfLaxCutoff
