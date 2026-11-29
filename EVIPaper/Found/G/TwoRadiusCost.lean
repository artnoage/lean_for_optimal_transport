module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.HKScaling
public import EVIPaper.Found.G.PhysicalScaling

/-! Author: codex. The cone cost identity for independently scaled radii. -/

@[expose] public section

namespace EVIPaper

open PhysicalCone
open scoped NNReal ENNReal

variable {X : Type*}

theorem ConePair.measurable_scaleRadii [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (r s : ℝ≥0) : Measurable (scaleRadii r s (X := X)) :=
  ((continuous_scale_const r.coe_nonneg).measurable.comp measurable_fst).prodMk
    ((continuous_scale_const s.coe_nonneg).measurable.comp measurable_snd)

/-- A balanced form of the two-radius cosine identity with only nonnegative terms.
It includes the apex in either coordinate and either scale zero. -/
theorem PhysicalCone.costSq_scale_two [Dist X] (r s : ℝ≥0) (p q : PhysicalCone X) :
    costSq (scale r p) (scale s q) + (r : ℝ) * s * (radius p ^ 2 + radius q ^ 2) =
      (r : ℝ) * s * costSq p q + (r : ℝ) ^ 2 * radius p ^ 2 + (s : ℝ) ^ 2 * radius q ^ 2 := by
  rcases eq_or_lt_of_le r.coe_nonneg with hr | hr
  · simp [← hr, radius_scale s.coe_nonneg, mul_pow]
  rcases eq_or_lt_of_le s.coe_nonneg with hs | hs
  · simp [← hs, radius_scale r.coe_nonneg, mul_pow]
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩ <;>
    simp [scale, hr, hs, costSq, radius, apex, positive] <;> ring

/-- The same identity in the extended nonnegative reals, ready to integrate against a plan. -/
theorem PhysicalCone.cost_scale_two [Dist X] (r s : ℝ≥0) (p q : PhysicalCone X) :
    cost (scale r p) (scale s q) +
        (r * s : ℝ≥0) * (ENNReal.ofReal (radius p ^ 2) + ENNReal.ofReal (radius q ^ 2)) =
      (r * s : ℝ≥0) * cost p q + (r ^ 2 : ℝ≥0) * ENNReal.ofReal (radius p ^ 2) +
        (s ^ 2 : ℝ≥0) * ENNReal.ofReal (radius q ^ 2) := by
  have h := congrArg ENNReal.ofReal (costSq_scale_two r s p q)
  have hpq := costSq_nonneg p q
  have hrs := costSq_nonneg (scale r p) (scale s q)
  simpa (disch := positivity) only [cost, ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ENNReal.ofReal_coe_nnreal, ENNReal.coe_mul, ENNReal.coe_pow] using h

end EVIPaper
