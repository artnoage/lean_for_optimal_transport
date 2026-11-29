module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! codex. Logarithmic entropy–transport on finite base-space measures and the
source assigned to a target set in Lemma 2.22. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory
open scoped ENNReal

variable {X : Type*}

/-- The transport cost in Definition 2.3, with infinite cost at the right angle. -/
noncomputable def cost [Dist X] (z : X × X) : ℝ≥0∞ :=
  if dist z.1 z.2 < Real.pi / 2 then
    ENNReal.ofReal (-2 * Real.log (Real.cos (dist z.1 z.2)))
  else ⊤

variable [MeasurableSpace X]

/-- The extended objective on all finite plans. Each marginal entropy is infinite
if the marginal fails to be absolutely continuous with respect to its endpoint. -/
noncomputable def objective [Dist X] (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) :
    ℝ≥0∞ :=
  InformationTheory.klDiv (γ : Measure (X × X)).fst μ +
    InformationTheory.klDiv (γ : Measure (X × X)).snd ν + ∫⁻ z, cost z ∂(γ : Measure (X × X))

/-- First marginal after restricting the target to `F`. -/
noncomputable def restrictedSource (γ : FiniteMeasure (X × X)) (F : Set X) : Measure X :=
  ((γ : Measure (X × X)).restrict (Prod.snd ⁻¹' F)).fst

/-- The derivative of the restricted first marginal with respect to the original
first marginal, chosen zero where the original marginal density vanishes. -/
noncomputable def selectedDensity (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X))
    (F : Set X) (x : X) : ℝ≥0∞ :=
  if (γ : Measure (X × X)).fst.rnDeriv μ x = 0 then 0
  else (restrictedSource γ F).rnDeriv (γ : Measure (X × X)).fst x

/-- The measure μ₀″ of (2.36). The density weights the source endpoint itself. -/
noncomputable def selectedSource (μ : FiniteMeasure X) (γ : FiniteMeasure (X × X)) (F : Set X) :
    Measure X :=
  (μ : Measure X).withDensity (selectedDensity μ γ F)

end EVIPaper.LogEntropyTransport
