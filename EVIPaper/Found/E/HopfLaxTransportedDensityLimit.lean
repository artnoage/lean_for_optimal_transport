module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.E.HopfLaxJacobianTime
import Mathlib.Tactic

/-! codex. The regular endpoint limit in LMS23 Corollary 5.5(3).
Continuity of the actual Jacobian and the squared radius controls the quotient (5.6a). -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]
    {s t : ℝ} {u v : E → EReal} {c : E → ℝ≥0∞} {x : E}

omit [MeasurableSpace E] [BorelSpace E] in
private theorem growth_sq_pos_of_factor_ne_zero
    (hF : hopfLaxCharFactor (t-s) (forwardHopfLax s u x).toReal ≠ 0) :
    0 < hopfLaxCharacteristicGrowth s t u x ^ 2 := by
  rw [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq]
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hF) (mul_nonneg (sq_nonneg _) (sq_nonneg _))

/-- At a differentiability point, a nonzero radial factor and positive Jacobian give
continuity of the characteristic density in time, including infinite source density. -/
theorem continuousAt_hopfLaxTransportedDensity (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hx : x ∈ hopfLaxDifferentiabilitySet m s u v)
    (hF : hopfLaxCharFactor (t-s) (forwardHopfLax s u x).toReal ≠ 0)
    (hJ : 0 < hopfLaxCharacteristicJacobian s t u v x) (c : E → ℝ≥0∞) :
    ContinuousAt (fun r ↦ hopfLaxTransportedDensity s r u v c x) t := by
  have hq : Continuous (fun r ↦ hopfLaxCharacteristicGrowth s r u x ^ 2) := by
    simp only [hopfLaxCharacteristicGrowth, hopfLaxCharGrowth_sq, hopfLaxCharFactor]
    fun_prop
  have hn := ENNReal.Tendsto.mul (tendsto_const_nhds (x := c x) (f := 𝓝 t))
    (Or.inr ENNReal.ofReal_ne_top) (ENNReal.tendsto_ofReal (hq.tendsto t))
    (Or.inl (ENNReal.ofReal_pos.mpr (growth_sq_pos_of_factor_ne_zero hF)).ne')
  have hd := (contDiffAt_hopfLaxCharacteristicDifferential hs hs' hu huv hx hF).2.continuousAt
  exact ENNReal.Tendsto.div hn (Or.inr (ENNReal.ofReal_pos.mpr hJ).ne') (ENNReal.tendsto_ofReal hd)
    (Or.inl ENNReal.ofReal_ne_top)

/-- In particular, approaching either regular endpoint through the physical open interval
gives the value of (5.6a) at that endpoint. -/
theorem tendsto_hopfLaxTransportedDensity_of_regular (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u)
    (hx : x ∈ hopfLaxDifferentiabilitySet m s u v)
    (hF : hopfLaxCharFactor (t-s) (forwardHopfLax s u x).toReal ≠ 0)
    (hJ : 0 < hopfLaxCharacteristicJacobian s t u v x) (c : E → ℝ≥0∞) :
    Tendsto (fun r ↦ hopfLaxTransportedDensity s r u v c x) (𝓝[Ioo (0 : ℝ) 1] t)
      (𝓝 (hopfLaxTransportedDensity s t u v c x)) :=
  (continuousAt_hopfLaxTransportedDensity hs hs' hu huv hx hF hJ c).continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] in
/-- A positive finite source density gives a positive finite regular endpoint summand. -/
theorem hopfLaxTransportedDensity_pos_lt_top
    (hF : hopfLaxCharFactor (t-s) (forwardHopfLax s u x).toReal ≠ 0)
    (hJ : 0 < hopfLaxCharacteristicJacobian s t u v x) (hc : 0 < c x) (hc' : c x ≠ ⊤) :
    0 < hopfLaxTransportedDensity s t u v c x ∧ hopfLaxTransportedDensity s t u v c x < ⊤ := by
  have hq := (ENNReal.ofReal_pos.mpr (growth_sq_pos_of_factor_ne_zero hF)).ne'
  exact ⟨ENNReal.div_pos_iff.mpr ⟨mul_ne_zero hc.ne' hq, ENNReal.ofReal_ne_top⟩,
    ENNReal.div_lt_top (ENNReal.mul_ne_top hc' ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hJ).ne'⟩

end EVIPaper
