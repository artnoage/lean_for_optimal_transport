/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import Mathlib

/-! Author: codex. Bounds for the curvature summand in G1 (5.5). -/

namespace Codex.EVI.G1.Bounds

/-- Normalization of the single radial path from radius 1 to radius 2. -/
theorem radial_midpoint :
    let r := ((1 : ℝ) + 2) / 2
    (1 / r, 2 / r) = (2 / 3, 4 / 3) ∧ ((2 / r) - (1 / r)) ^ 2 = 4 / 9 := by
  norm_num

/-- At θ=1/2 the curvature coefficient in T2 can invalidate the bare-distance bound.
Here q is D₁/sin(D₁) with its continuous value at zero, and K=100. -/
theorem weighted_example {c q : ℝ} (hc : 0 < c) (hq : 1 ≤ q) :
    let K' := 1 + (2 * Real.sqrt 2 / c ^ 2) * q ^ 2 * (2 * q + 100 / 2)
    4 / c ^ 2 < K' * (1 / 2) * (1 - 1 / 2) * ((4 / 3 - 2 / 3 : ℝ) ^ 2) := by
  dsimp only
  have hprod : (1 : ℝ) * 1 ^ 2 * 50 ≤ Real.sqrt 2 * q ^ 2 * (2 * q + 100 / 2) := by
    gcongr
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · linarith
  field_simp
  nlinarith [sq_nonneg c]

/-- Usable uniform bound on the full curvature term of (5.5). -/
theorem weighted_bound {c K θ D : ℝ} (hK : 0 ≤ K)
    (hD : D ^ 2 ≤ 4 / c ^ 2) :
    K * θ * (1-θ) * D ^ 2 ≤ K / c ^ 2 := by
  have hfrac : θ * (1-θ) ≤ 1 / 4 := by nlinarith [sq_nonneg (θ - 1 / 2)]
  calc
    _ = K * ((θ * (1-θ)) * D ^ 2) := by ring
    _ ≤ K * ((1/4) * (4 / c ^ 2)) := by
      gcongr
    _ = _ := by ring

#print axioms radial_midpoint
#print axioms weighted_example
#print axioms weighted_bound

end Codex.EVI.G1.Bounds
