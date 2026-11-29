/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Tactic

/-!
# The constants in LMS23 Theorem 4.3

Author: codex

The one-dimensional infimum below is (4.2) on the data used here. Each finite
datum has a positive denominator at every time at which it is used. The inverse
denominator for an infinite datum is zero by the paper's convention.
-/

namespace Codex.LMS23.ContactEstimates

open Real Set
open scoped Classical

private noncomputable def overlap (x y : ℝ) : ℝ :=
  cos (min |x - y| (π / 2)) ^ 2

private noncomputable def weight (t : ℝ) (u : EReal) : ℝ :=
  if u = ⊤ then 0 else (1 + 2 * t * u.toReal)⁻¹

noncomputable def hopf (u : ℝ → EReal) (t x : ℝ) : ℝ :=
  sInf (range fun y : ℝ ↦ (1 - overlap x y * weight t (u y)) / (2 * t))

private theorem overlap_self (x : ℝ) : overlap x x = 1 := by
  simp [overlap, min_eq_left pi_div_two_pos.le]

private theorem constant_value {t : ℝ} (ht : 0 < t) (u : EReal) (hu : 0 ≤ weight t u) (x : ℝ) :
    hopf (fun _ ↦ u) t x = (1 - weight t u) / (2 * t) := by
  unfold hopf
  apply IsLeast.csInf_eq
  refine ⟨⟨x, by simp [overlap_self]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h : overlap x y ≤ 1 := cos_sq_le_one _
  linarith [mul_le_mul_of_nonneg_right h hu]

noncomputable def spike (y : ℝ) : EReal := if y = 0 then 0 else ⊤

theorem spike_data : LowerSemicontinuous spike ∧ ∀ x, 0 ≤ spike x := by
  have h₀ (x : ℝ) : 0 ≤ spike x := by unfold spike; split <;> simp
  refine ⟨?_, h₀⟩
  intro x b hb
  by_cases hx : x = 0
  · have h : b < 0 := by simpa [spike, hx] using hb
    exact Filter.Eventually.of_forall (fun y ↦ h.trans_le (h₀ y))
  · filter_upwards [eventually_ne_nhds hx] with y hy
    simpa [spike, hy] using (show b < ⊤ by simpa [spike, hx] using hb)

theorem spike_value {t : ℝ} (ht : 0 < t) (x : ℝ) :
    hopf spike t x = (1 - overlap x 0) / (2 * t) := by
  unfold hopf
  apply IsLeast.csInf_eq
  refine ⟨⟨0, by simp [spike, weight]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  by_cases hy : y = 0
  · simp [hy, spike, weight]
  · have hz : weight t (spike y) = 0 := by simp [spike, hy, weight]
    change _ ≤ (1 - overlap x y * weight t (spike y)) / (2 * t)
    rw [hz, mul_zero, sub_zero]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : 0 ≤ overlap x 0 := sq_nonneg _
    linarith

theorem zero_value {t : ℝ} (ht : 0 < t) (x : ℝ) : hopf (fun _ ↦ 0) t x = 0 := by
  rw [constant_value ht 0 (by simp [weight])]
  simp [weight]

/-- The zero terminal datum is dual-admissible, and the origin is an interior contact point. -/
theorem compatible_and_contact :
    (∀ x, 0 ≤ hopf spike 1 x) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, hopf spike t 0 = -hopf (fun _ ↦ 0) (1 - t) 0 := by
  constructor
  · intro x
    rw [spike_value (by norm_num : (0 : ℝ) < 1)]
    apply div_nonneg (sub_nonneg.mpr (cos_sq_le_one _)) (by norm_num)
  · intro t ht
    rw [spike_value ht.1, overlap_self, zero_value (sub_pos.mpr ht.2)]
    simp

private noncomputable def modulus (a t : ℝ) : ℝ := 1 / (t * (1 + 2 * a * t))

private theorem overlap_quarters :
    overlap (π / 4) 0 = 1 / 2 ∧ overlap (-(π / 4)) 0 = 1 / 2 := by
  have h₀ : 0 ≤ π / 4 := by positivity
  have h₁ : π / 4 ≤ π / 2 := by linarith [pi_pos]
  simp only [overlap, sub_zero, abs_neg, abs_of_nonneg h₀, min_eq_left h₁, cos_pi_div_four]
  constructor <;> nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Even the lower inequality of printed (4.40) admits no slope at the contact point. -/
theorem printed_lower_bound_fails :
    ¬ ∃ p : ℝ, ∀ y : ℝ, hopf spike (1 / 4) y - hopf spike (1 / 4) 0 -
      modulus 0 (1 - 1 / 4) / 2 * |y| ^ 2 ≤ p * y := by
  rintro ⟨p, hp⟩
  have hpRight := hp (π / 4)
  have hpLeft := hp (-(π / 4))
  have hπ : π * π < (4 : ℝ) * 4 := mul_self_lt_mul_self pi_pos.le pi_lt_four
  have h₀ : 0 ≤ π / 4 := by positivity
  simp only [spike_value (by norm_num : (0 : ℝ) < 1 / 4), overlap_self,
    overlap_quarters.1, overlap_quarters.2, abs_neg, abs_of_nonneg h₀, modulus] at hpRight hpLeft
  nlinarith

/-- With zero data, the printed parameter range permits a negative Lipschitz bound in (3). -/
theorem printed_lipschitz_constant_fails :
    ¬ ∃ C : ℝ, 0 ≤ C ∧ C ≤ 2 * (modulus 0 (1 / 3) + modulus (-1) (1 - 1 / 3)) := by
  rintro ⟨C, hC, h⟩
  norm_num [modulus] at h
  linarith

/-- The proof of (4.40) must add or subtract the gradient of its quadratic correction. -/
theorem support_slope_translation (f₀ f₁ g₀ g₁ A B p q x y : ℝ) :
    (f₁ - A * y ^ 2 / 2 - (f₀ - A * x ^ 2 / 2) ≤ p * (y - x) ↔
      f₁ - f₀ - A * (y - x) ^ 2 / 2 ≤ (p + A * x) * (y - x)) ∧
    (q * (y - x) ≤ g₁ + B * y ^ 2 / 2 - (g₀ + B * x ^ 2 / 2) ↔
      (q - B * x) * (y - x) ≤ g₁ - g₀ + B * (y - x) ^ 2 / 2) := by
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- At x = 1 and t = 1/2 the two regularised zero potentials admit unequal supporting slopes. -/
theorem unshifted_slopes_differ :
    (∀ y : ℝ, -y ^ 2 + 1 ≤ -2 * (y - 1)) ∧
    (∀ y : ℝ, 2 * (y - 1) ≤ y ^ 2 - 1) ∧ (-2 : ℝ) ≠ 2 := by
  refine ⟨fun y ↦ ?_, fun y ↦ ?_, by norm_num⟩ <;> nlinarith [sq_nonneg (y - 1)]

/-- The two extremal spatially constant forward potentials at an interior time. -/
theorem radial_potentials {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    hopf (fun _ ↦ ⊤) s x = 1 / (2 * s) ∧
    hopf (fun _ ↦ ((-(1 / 2) : ℝ) : EReal)) s x = -1 / (2 * (1 - s)) := by
  have hw : weight s ((-(1 / 2) : ℝ) : EReal) = (1 - s)⁻¹ := by
    simp [weight]
    ring
  constructor
  · rw [constant_value hs.1 ⊤ (by simp [weight])]
    simp [weight]
  · rw [constant_value hs.1 _ (by rw [hw]; positivity [sub_pos.mpr hs.2]), hw]
    field_simp [ne_of_gt hs.1, ne_of_gt (sub_pos.mpr hs.2)]
    ring

/-- Formula (4.44) gives both radial factors for every target time, including the endpoints. -/
theorem radial_factors {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (t x : ℝ) :
    1 + 2 * (t - s) * hopf (fun _ ↦ ⊤) s x = t / s ∧
    1 + 2 * (t - s) * hopf (fun _ ↦ ((-(1 / 2) : ℝ) : EReal)) s x = (1 - t) / (1 - s) := by
  rw [(radial_potentials hs x).1, (radial_potentials hs x).2]
  constructor <;> field_simp [ne_of_gt hs.1, ne_of_gt (sub_pos.mpr hs.2)] <;> ring

#print axioms spike_data
#print axioms spike_value
#print axioms zero_value
#print axioms compatible_and_contact
#print axioms printed_lower_bound_fails
#print axioms printed_lipschitz_constant_fails
#print axioms support_slope_translation
#print axioms unshifted_slopes_differ
#print axioms radial_potentials
#print axioms radial_factors

end Codex.LMS23.ContactEstimates
