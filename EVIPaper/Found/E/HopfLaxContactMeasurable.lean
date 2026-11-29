module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactDifferential
public import EVIPaper.Found.M.FullDensityDifferential
public import EVIPaper.Found.M.MeasurableFullDensity
public import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! codex. The Borel domain and a measurable representative of the actual contact
differential. The representative agrees at every point of (4.57). -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- At a full-density contact, every globally Lipschitz extension of the contact gradient
has the specified derivative. Equality on the contact set suffices. -/
theorem hasFDerivAt_hopfLaxContactGradient_extension {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) {g : E → E} {K : NNReal}
    (hL : LipschitzWith K g) (heq : EqOn (hopfLaxContactGradient s u) g (hopfLaxContactSet s u v)) :
    HasFDerivAt g (hopfLaxContactDifferential s u v x) x :=
  hx.1.2.hasFDerivAt_of_lipschitzWith hx.1.1 hL
    ((hasFDerivWithinAt_hopfLaxContactGradient hx).congr' heq.symm hx.1.1)

/-- The relative differentiability domain is the intersection of the density set and the
ordinary differentiability set of any globally Lipschitz extension of the contact gradient. -/
theorem hopfLaxDifferentiabilitySet_eq_inter_extension {s : ℝ} {u v : E → EReal}
    {g : E → E} {K : NNReal} (hL : LipschitzWith K g)
    (heq : EqOn (hopfLaxContactGradient s u) g (hopfLaxContactSet s u v)) :
    hopfLaxDifferentiabilitySet μ s u v = hopfLaxDensitySet μ s u v ∩ {x | DifferentiableAt ℝ g x} := by
  ext x
  constructor
  · intro hx
    exact ⟨hx.1, (hasFDerivAt_hopfLaxContactGradient_extension hx hL heq).differentiableAt⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, (h.differentiableWithinAt.hasFDerivWithinAt.congr' heq hx.1).differentiableWithinAt⟩

/-- The full-density subset of an interior contact fibre is Borel. -/
theorem measurableSet_hopfLaxDensitySet (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    MeasurableSet (hopfLaxDensitySet μ s u v) := by
  have h := measurable_hopfLaxContactSet hs hs' hu huv
  exact h.inter (measurableSet_fullDensityAt μ h)

/-- The actual domain (4.57) is Borel. -/
theorem measurableSet_hopfLaxDifferentiabilitySet (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    MeasurableSet (hopfLaxDifferentiabilitySet μ s u v) := by
  obtain ⟨g, hL, heq⟩ := (lipschitzOnWith_hopfLaxContactGradient hs hs' hu huv).extend_finite_dimension
  rw [hopfLaxDifferentiabilitySet_eq_inter_extension hL heq]
  exact (measurableSet_hopfLaxDensitySet μ hs hs' hu huv).inter (measurableSet_of_differentiableAt ℝ g)

/-- The differential has a globally Borel operator-valued representative that agrees at
every point of the differentiability domain. -/
theorem exists_measurable_hopfLaxContactDifferential (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    ∃ J : E → (E →L[ℝ] E), Measurable J ∧
      EqOn J (hopfLaxContactDifferential s u v) (hopfLaxDifferentiabilitySet μ s u v) := by
  obtain ⟨g, hL, heq⟩ := (lipschitzOnWith_hopfLaxContactGradient hs hs' hu huv).extend_finite_dimension
  exact ⟨fderiv ℝ g, measurable_fderiv ℝ g,
    fun _ hx ↦ (hasFDerivAt_hopfLaxContactGradient_extension hx hL heq).fderiv⟩

end EVIPaper
