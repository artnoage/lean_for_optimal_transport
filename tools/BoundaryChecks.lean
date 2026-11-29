/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Sec2.EVI
import EVIPaper.Sec2.Energy

/-! Regression checks for the definition boundaries identified in the Antigravity audit.
These are concrete examples and conditional checks, not measure-level theorems. -/

open Set Filter Topology EVIPaper.Sec2

namespace AntigravityBoundaryChecks

theorem slope_const_top : metricSlope (fun _ : ℝ => (⊤ : EReal)) 0 = ⊤ := by
  apply metricSlope_of_not_mem_dom
  simp [dom]

theorem slope_const_zero : metricSlope (fun _ : ℝ => (0 : EReal)) 0 = 0 := by
  rw [metricSlope_eq_of_mem_dom (show (0 : ℝ) ∈ dom (fun _ => (0 : EReal)) by simp [dom])]
  simp

theorem envelope_at_zero :
    moreauYosida (fun x : ℝ => ((x ^ 2 : ℝ) : EReal)) 0 2 = ((4 : ℝ) : EReal) := by
  rw [moreauYosida_zero]
  norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]

theorem infinite_negative_initial_slope {E : ℝ → ℝ} (h : slopeZero E = ⊥) :
    slopeZeroNeg E = ⊤ := by
  simp [slopeZeroNeg, h]

theorem zero_distance_strict_drop {X : Type*} [PseudoMetricSpace X] {φ : X → EReal}
    {x y : X} (hd : dist x y = 0) (he : φ y < φ x) : slopeQuotient φ x y = ⊤ := by
  simp [slopeQuotient, hd, he]

theorem zero_distance_equal_energy {X : Type*} [PseudoMetricSpace X] {φ : X → EReal}
    {x y : X} (hd : dist x y = 0) (he : φ y = φ x) : slopeQuotient φ x y = 0 := by
  simp [slopeQuotient, hd, he]

theorem no_infinite_observer {X : Type*} [PseudoMetricSpace X] {φ : X → EReal}
    {lam : ℝ} {W : Set X} {u : ℝ → X} (h : IsEVISolutionOn φ lam W u)
    {w : X} (hw : w ∈ W) : φ w ≠ ⊤ := ne_of_lt (h.observer_mem_dom hw)

#print axioms slope_const_top
#print axioms slope_const_zero
#print axioms envelope_at_zero
#print axioms infinite_negative_initial_slope
#print axioms zero_distance_strict_drop
#print axioms zero_distance_equal_energy
#print axioms no_infinite_observer

end AntigravityBoundaryChecks
