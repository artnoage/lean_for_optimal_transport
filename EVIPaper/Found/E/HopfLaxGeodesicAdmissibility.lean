module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxDualTimeSteps
public import EVIPaper.Found.E.HopfLaxMeasureDuality

/-! codex. The forward and backward potentials of LMS23 Theorem 5.1 satisfy the
pointwise dual product constraint on every physical time step, including the two
terminal times, at all finite pairs. -/

@[expose] public section

namespace EVIPaper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s t : ℝ} {u v : E → EReal}

/-- The dual cosine product inequality for two forward profiles on a physical subinterval. -/
theorem forwardHopfLax_timeStep_factor_product (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hu : ∀ x, ((-1 / 2 : ℝ) : EReal) ≤ u x) (x y : E)
    (hx : forwardHopfLax s u x ≠ ⊤) (hy : forwardHopfLax t u y ≠ ⊥) :
    hopfLaxCos (dist x y) ^ 2 ≤
      (1 + 2 * (t - s) * (forwardHopfLax s u x).toReal) *
        (1 - 2 * (t - s) * (forwardHopfLax t u y).toReal) :=
  hopfLaxCos_sq_le_product_of_admissible (sub_pos.mpr hst)
    (forwardHopfLax_timeStep_floor hs hst ht hu) (forwardHopfLax_timeStep_order hs hst ht hu)
    x y hx hy

/-- The same constraint for the backward profiles, for increasing physical times. -/
theorem backwardHopfLax_timeStep_factor_product (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1)
    (hv : ∀ y, v y ≤ ((1 / 2 : ℝ) : EReal)) (x y : E)
    (hx : backwardHopfLax (1 - s) v x ≠ ⊤) (hy : backwardHopfLax (1 - t) v y ≠ ⊥) :
    hopfLaxCos (dist x y) ^ 2 ≤
      (1 + 2 * (t - s) * (backwardHopfLax (1 - s) v x).toReal) *
        (1 - 2 * (t - s) * (backwardHopfLax (1 - t) v y).toReal) :=
  hopfLaxCos_sq_le_product_of_admissible (sub_pos.mpr hst)
    (backwardHopfLax_timeStep_floor hst ht v) (backwardHopfLax_timeStep_order hs hst ht hv)
    x y hx hy

end EVIPaper
