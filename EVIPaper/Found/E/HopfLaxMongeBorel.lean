module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxCharacteristicMaps
public import EVIPaper.Found.G.LETMongeGeometry
import Mathlib.Tactic

/-! codex. Borel measurability on the whole base of the characteristic representatives
in LMS23, Theorem 5.2. At a vanishing characteristic factor the total quotient in the
spatial map is zero. -/

@[expose] public section

namespace EVIPaper

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]

/-- The total spatial gradient of the forward profile is Borel on the whole base. -/
theorem measurable_hopfLaxContactGradient (s : ℝ) (u : E → EReal) :
    Measurable (hopfLaxContactGradient s u) :=
  LogEntropyTransport.measurable_logMongeGradient (forwardHopfLax s u)

private theorem measurable_forwardCharFactor {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u : X → EReal}
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (fun x ↦ hopfLaxCharFactor (t - s) (forwardHopfLax s u x).toReal) := by
  have hf := (lipschitzWith_forwardHopfLax (a := -1 / 2) hs (by linarith) hu).continuous.measurable
  exact measurable_const.add (measurable_const.mul hf)

variable {s : ℝ} {u : E → EReal}

/-- The actual spatial characteristic is Borel at every target time, including collapse. -/
theorem measurable_hopfLaxCharacteristicMap [SecondCountableTopology E] (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (hopfLaxCharacteristicMap s t u) :=
  measurable_id.add (contDiff_radialArctan.continuous.measurable.comp
    ((measurable_const.div (measurable_forwardCharFactor hs hs' hu t)).smul
      (measurable_hopfLaxContactGradient s u)))

/-- The real characteristic growth is Borel at every target time. -/
theorem measurable_hopfLaxCharacteristicGrowth (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (hopfLaxCharacteristicGrowth s t u) :=
  Real.continuous_sqrt.measurable.comp (((measurable_forwardCharFactor hs hs' hu t).pow_const 2).add
    (measurable_const.mul ((measurable_hopfLaxContactGradient s u).norm.pow_const 2)))

/-- The nonnegative radius used for weighted pushforward is Borel on the whole base. -/
theorem measurable_hopfLaxCharacteristicGrowth_toNNReal (hs : 0 < s) (hs' : s < 1)
    (hu : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (t : ℝ) :
    Measurable (fun x ↦ (hopfLaxCharacteristicGrowth s t u x).toNNReal) :=
  continuous_real_toNNReal.measurable.comp (measurable_hopfLaxCharacteristicGrowth hs hs' hu t)

end EVIPaper
