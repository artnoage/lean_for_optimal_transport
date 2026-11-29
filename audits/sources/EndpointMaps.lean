/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# The endpoint maps in LMS23, Theorem 4.3 and Example 4.5

Author: codex

Work on the real line with unit masses at 0 and π/2 and base time 1/2.
The functions below are the explicit scalar formulas (4.43), (4.44), and (4.51).
The convention on the critical set is the one in Theorem 4.3(5).
-/

namespace Codex.LMS23.EndpointMaps

open Real Set

private noncomputable abbrev p : ℝ := π / 2

private noncomputable def potential (x : ℝ) : ℝ := 1 - 2 * cos x ^ 2

private noncomputable def gradient (x : ℝ) : ℝ := 4 * sin x * cos x

/-- Both clipped potentials from (4.51) coincide on the whole segment. -/
theorem midpoint_contact {x : ℝ} (hx : x ∈ Icc 0 p) :
    1 - 2 * cos (min |x| p) ^ 2 = potential x ∧
    2 * cos (min |p - x| p) ^ 2 - 1 = potential x := by
  rw [abs_of_nonneg hx.1, min_eq_left hx.2, abs_of_nonneg (sub_nonneg.mpr hx.2),
    min_eq_left (sub_le_self _ hx.1), cos_pi_div_two_sub]
  unfold potential
  exact ⟨rfl, by nlinarith [sin_sq_add_cos_sq x]⟩

theorem potential_derivative (x : ℝ) : HasDerivAt potential (gradient x) x := by
  unfold potential gradient
  convert (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_cos x).pow 2).const_mul 2) using 1
  ring

/-- Position at the target time 1/2 + τ, using the fixed-coordinate convention at zero gradient. -/
noncomputable def position (τ x : ℝ) : ℝ :=
  if gradient x = 0 then x else x + arctan (τ * gradient x / (1 + 2 * τ * potential x))

private theorem interior_factors {x : ℝ} (hx : x ∈ Ioo 0 p) :
    0 < sin x ∧ 0 < cos x ∧ gradient x ≠ 0 := by
  have hs := sin_pos_of_pos_of_lt_pi hx.1 (lt_trans hx.2 (half_lt_self pi_pos))
  have hc := cos_pos_of_mem_Ioo ⟨lt_trans (neg_lt_zero.mpr pi_div_two_pos) hx.1, hx.2⟩
  exact ⟨hs, hc, by unfold gradient; positivity⟩

private theorem one_sub_potential (x : ℝ) : 1 - potential x = 2 * cos x ^ 2 := by
  unfold potential
  ring

private theorem one_add_potential (x : ℝ) : 1 + potential x = 2 * sin x ^ 2 := by
  unfold potential
  nlinarith [sin_sq_add_cos_sq x]

/-- Every interior point goes to 0 at time 0 and to π/2 at time 1. -/
theorem interior_positions {x : ℝ} (hx : x ∈ Ioo 0 p) :
    position (-(1 / 2)) x = 0 ∧ position (1 / 2) x = p := by
  obtain ⟨hs, hc, hg⟩ := interior_factors hx
  have ha : arctan (tan x) = x :=
    arctan_tan (lt_trans (neg_lt_zero.mpr pi_div_two_pos) hx.1) hx.2
  have hb : arctan (tan (p - x)) = p - x :=
    arctan_tan (lt_trans (neg_lt_zero.mpr pi_div_two_pos) (sub_pos.mpr hx.2))
      (sub_lt_self _ hx.1)
  simp only [position, ite_eq_right hg]
  constructor
  · rw [show (1 : ℝ) + 2 * (-(1 / 2)) * potential x = 1 - potential x by ring,
      one_sub_potential]
    have hr : -(1 / 2) * gradient x / (2 * cos x ^ 2) = -tan x := by
      unfold gradient
      rw [tan_eq_sin_div_cos]
      field_simp [hc.ne']
      ring
    rw [hr, arctan_neg, ha]
    ring
  · rw [show (1 : ℝ) + 2 * (1 / 2) * potential x = 1 + potential x by ring, one_add_potential]
    have hr : 1 / 2 * gradient x / (2 * sin x ^ 2) = tan (p - x) := by
      unfold gradient
      rw [tan_eq_sin_div_cos, sin_pi_div_two_sub, cos_pi_div_two_sub]
      field_simp [hs.ne']
      ring
    rw [hr, hb]
    ring

theorem critical_positions (τ : ℝ) : position τ 0 = 0 ∧ position τ p = p := by
  simp [position, gradient, p]

private theorem small_gap {δ : ℝ} (hδ : 0 < δ) :
    ∃ e : ℝ, 0 < e ∧ e < δ ∧ e < p := by
  refine ⟨min δ p / 2, half_pos (lt_min hδ pi_div_two_pos), ?_, ?_⟩
  · exact lt_of_lt_of_le (half_lt_self (lt_min hδ pi_div_two_pos)) (min_le_left _ _)
  · exact lt_of_lt_of_le (half_lt_self (lt_min hδ pi_div_two_pos)) (min_le_right _ _)

private theorem jump {f : ℝ → ℝ} {c : ℝ}
    (witness : ∀ δ > 0, ∃ x ∈ Icc 0 p, dist x c < δ ∧ dist (f x) (f c) = p) :
    ¬ ContinuousWithinAt f (Icc 0 p) c := by
  intro h
  obtain ⟨δ, hδ, hall⟩ := Metric.continuousWithinAt_iff.mp h (p / 2) (half_pos pi_div_two_pos)
  obtain ⟨x, hx, hxc, hfx⟩ := witness δ hδ
  have hh := hall hx hxc
  rw [hfx] at hh
  exact (not_lt.mpr (half_le_self pi_div_two_pos.le)) hh

/-- Each map fails continuity at the endpoint where its growth factor vanishes. -/
theorem endpoint_discontinuities :
    (¬ ContinuousWithinAt (position (-(1 / 2))) (Icc 0 p) p) ∧
    (¬ ContinuousWithinAt (position (1 / 2)) (Icc 0 p) 0) := by
  constructor
  · apply jump
    intro δ hδ
    obtain ⟨e, he, heδ, hep⟩ := small_gap hδ
    have hx : p - e ∈ Ioo 0 p := ⟨sub_pos.mpr hep, sub_lt_self _ he⟩
    refine ⟨p - e, ⟨hx.1.le, hx.2.le⟩, ?_, ?_⟩
    · simpa [Real.dist_eq, show p - e - p = -e by ring, abs_of_pos he] using heδ
    · rw [(interior_positions hx).1, (critical_positions _).2]
      simp [Real.dist_eq, abs_of_pos pi_div_two_pos]
  · apply jump
    intro δ hδ
    obtain ⟨e, he, heδ, hep⟩ := small_gap hδ
    refine ⟨e, ⟨he.le, hep.le⟩, ?_, ?_⟩
    · simpa [Real.dist_eq, abs_of_pos he] using heδ
    · rw [(interior_positions ⟨he, hep⟩).2, (critical_positions _).1]
      simp

theorem no_endpoint_lipschitz (K : NNReal) :
    (¬ LipschitzOnWith K (position (-(1 / 2))) (Icc 0 p)) ∧
    (¬ LipschitzOnWith K (position (1 / 2)) (Icc 0 p)) := by
  exact ⟨fun h ↦ endpoint_discontinuities.1 (h.continuousOn p ⟨pi_div_two_pos.le, le_rfl⟩),
    fun h ↦ endpoint_discontinuities.2 (h.continuousOn 0 ⟨le_rfl, pi_div_two_pos.le⟩)⟩

/-- The two polynomials for q² in (4.44) simplify to 4 cos² x and 4 sin² x. -/
theorem endpoint_weight_squares (x : ℝ) :
    (1 - potential x) ^ 2 + (-(1 / 2) * gradient x) ^ 2 = 4 * cos x ^ 2 ∧
    (1 + potential x) ^ 2 + (1 / 2 * gradient x) ^ 2 = 4 * sin x ^ 2 := by
  rw [one_sub_potential, one_add_potential]
  unfold gradient
  constructor
  · linear_combination 4 * cos x ^ 2 * sin_sq_add_cos_sq x
  · linear_combination 4 * sin x ^ 2 * sin_sq_add_cos_sq x

open MeasureTheory

private theorem unit_dirac_support (z : ℝ) : (Measure.dirac z).support = {z} := by
  apply Subset.antisymm
  · exact Measure.support_subset_of_isClosed isClosed_singleton
      ((mem_ae_dirac_iff (measurableSet_singleton z)).2 rfl)
  · apply singleton_subset_iff.mpr
    apply (Measure.mem_support_iff_forall z).2
    intro U hU
    rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
    exact zero_lt_one

/-- The last sentence of Example 4.5 cannot include either endpoint time. -/
theorem endpoint_measure_supports :
    (Measure.dirac (0 : ℝ)).support ≠ Icc 0 p ∧ (Measure.dirac p).support ≠ Icc 0 p := by
  rw [unit_dirac_support, unit_dirac_support]
  constructor
  · intro h
    have hm : p ∈ ({0} : Set ℝ) := h.symm ▸ ⟨pi_div_two_pos.le, le_rfl⟩
    exact pi_div_two_pos.ne' (mem_singleton_iff.mp hm)
  · intro h
    have hm : (0 : ℝ) ∈ ({p} : Set ℝ) := h.symm ▸ ⟨le_rfl, pi_div_two_pos.le⟩
    exact pi_div_two_pos.ne (mem_singleton_iff.mp hm)

/-- At a fixed initial point and intermediate time, time continuity extends (4.45)
for both position and growth from interior to endpoint target times. -/
theorem concatenation_at_endpoints {X : Type*} [TopologicalSpace X] [T2Space X]
    {direct after : ℝ → X} {qDirect qAfter : ℝ → ℝ} (qFirst : ℝ)
    (hd : ContinuousOn direct (Icc 0 1)) (ha : ContinuousOn after (Icc 0 1))
    (hqd : ContinuousOn qDirect (Icc 0 1)) (hqa : ContinuousOn qAfter (Icc 0 1))
    (interior : ∀ t ∈ Ioo (0 : ℝ) 1, after t = direct t ∧ qAfter t * qFirst = qDirect t) :
    ∀ t ∈ Icc (0 : ℝ) 1, after t = direct t ∧ qAfter t * qFirst = qDirect t := by
  have h : EqOn (fun t ↦ (after t, qAfter t * qFirst)) (fun t ↦ (direct t, qDirect t))
      (Ioo (0 : ℝ) 1) := fun t ht ↦ Prod.ext (interior t ht).1 (interior t ht).2
  have hh := h.of_subset_closure (ha.prodMk (hqa.mul continuousOn_const)) (hd.prodMk hqd)
    Ioo_subset_Icc_self (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)])
  intro t ht
  exact Prod.mk.inj (hh ht)

#print axioms midpoint_contact
#print axioms potential_derivative
#print axioms interior_positions
#print axioms critical_positions
#print axioms endpoint_discontinuities
#print axioms no_endpoint_lipschitz
#print axioms endpoint_weight_squares
#print axioms endpoint_measure_supports
#print axioms concatenation_at_endpoints

end Codex.LMS23.EndpointMaps
