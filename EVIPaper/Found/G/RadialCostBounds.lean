module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.PhysicalCost

/-! Author: codex. Radial bounds use only the bounds -1 ≤ cos ≤ 1.
No metric axiom or measurability of the base distance is needed. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

variable {X : Type*} [Dist X]

/-- The squared radial difference is dominated by the physical squared cost. -/
theorem radius_sub_sq_le_costSq (p q : PhysicalCone X) :
    (radius p - radius q) ^ 2 ≤ costSq p q := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · simp [radius, costSq]
  · simp [radius, costSq]
  · simp [radius, costSq]
  · change (p.2.1 - q.2.1) ^ 2 ≤ p.2.1 ^ 2 + q.2.1 ^ 2 -
      2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi)
    have h := mul_nonneg (mul_nonneg p.2.2.le q.2.2.le)
      (sub_nonneg.mpr (Real.cos_le_one (min (dist p.1 q.1) Real.pi)))
    nlinarith

/-- Twice the sum of radial squares dominates the physical squared cost. -/
theorem costSq_le_two_radius_sq (p q : PhysicalCone X) :
    costSq p q ≤ 2 * (radius p ^ 2 + radius q ^ 2) := by
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩
  · simp [radius, costSq]
  · simp only [radius, costSq, Sum.elim_inl, Sum.elim_inr, zero_pow two_ne_zero, zero_add]
    nlinarith [sq_nonneg q.2.1]
  · simp only [radius, costSq, Sum.elim_inl, Sum.elim_inr, zero_pow two_ne_zero, add_zero]
    nlinarith [sq_nonneg p.2.1]
  · change p.2.1 ^ 2 + q.2.1 ^ 2 -
      2 * p.2.1 * q.2.1 * Real.cos (min (dist p.1 q.1) Real.pi) ≤
        2 * (p.2.1 ^ 2 + q.2.1 ^ 2)
    have hc : 0 ≤ 1 + Real.cos (min (dist p.1 q.1) Real.pi) := by
      linarith [Real.neg_one_le_cos (min (dist p.1 q.1) Real.pi)]
    nlinarith [mul_nonneg (mul_nonneg p.2.2.le q.2.2.le) hc,
      sq_nonneg (p.2.1 - q.2.1)]

end EVIPaper.PhysicalCone
