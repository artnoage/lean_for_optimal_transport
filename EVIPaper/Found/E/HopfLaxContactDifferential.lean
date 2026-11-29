module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxContactGradient
public import EVIPaper.Found.M.ContactDensity
public import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Tactic

/-! codex. Full-density and relative differentiability sets of the actual
Hopf–Lax contact gradient in LMS23 (4.52), (4.53) and (4.57). -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]

/-- The contact points of Lebesgue density one, using the closed-ball ratio (4.52).
The additive Haar measure may have any normalization. -/
def hopfLaxDensitySet (μ : Measure E) (s : ℝ) (u v : E → EReal) : Set E :=
  {x ∈ hopfLaxContactSet s u v | FullDensityAt μ (hopfLaxContactSet s u v) x}

/-- The points of (4.57) at which the common gradient has a relative Fréchet derivative. -/
def hopfLaxDifferentiabilitySet (μ : Measure E) (s : ℝ) (u v : E → EReal) : Set E :=
  {x ∈ hopfLaxDensitySet μ s u v | DifferentiableWithinAt ℝ (hopfLaxContactGradient s u)
    (hopfLaxContactSet s u v) x}

/-- The contact-gradient differential in (4.53), evaluated on its differentiability set. -/
noncomputable def hopfLaxContactDifferential (s : ℝ) (u v : E → EReal) (x : E) : E →L[ℝ] E :=
  fderivWithin ℝ (hopfLaxContactGradient s u) (hopfLaxContactSet s u v) x

variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Borel measurability of the interior contact fibre under admissibility. -/
theorem measurable_hopfLaxContactSet {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    {u v : E → EReal} (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    MeasurableSet (hopfLaxContactSet s u v) :=
  (isClosed_hopfLaxContactSet hs hs' hu
    (fun z ↦ (huv z).trans (by simpa only [mul_one] using forwardHopfLax_le_cap zero_lt_one u z))).measurableSet

/-- Almost every contact point has full density in its contact fibre. -/
theorem measure_hopfLaxContactSet_sdiff_densitySet (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    μ (hopfLaxContactSet s u v \ hopfLaxDensitySet μ s u v) = 0 := by
  have hd := (ae_restrict_iff' (measurable_hopfLaxContactSet hs hs' hu huv)).mp
    (ae_fullDensityAt μ (hopfLaxContactSet s u v))
  apply measure_mono_null _ (ae_iff.mp hd)
  exact fun _ hx h ↦ hx.2 ⟨hx.1, h hx.1⟩

/-- At every full-density contact the differential of any map within the contact fibre is unique. -/
theorem eq_of_hasFDerivWithinAt_hopfLaxDensitySet {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxDensitySet μ s u v) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {A B : E →L[ℝ] F}
    (hA : HasFDerivWithinAt f A (hopfLaxContactSet s u v) x)
    (hB : HasFDerivWithinAt f B (hopfLaxContactSet s u v) x) : A = B :=
  hx.2.uniqueDiffWithinAt.eq hA hB

/-- Rademacher's theorem and Lebesgue density give the full-measure domain (4.57). -/
theorem measure_hopfLaxContactSet_sdiff_differentiabilitySet (μ : Measure E) [μ.IsAddHaarMeasure]
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) {u v : E → EReal}
    (hu : ∀ z, ((-1 / 2 : ℝ) : EReal) ≤ u z) (huv : v ≤ forwardHopfLax 1 u) :
    μ (hopfLaxContactSet s u v \ hopfLaxDifferentiabilitySet μ s u v) = 0 := by
  have hd := (ae_restrict_iff' (measurable_hopfLaxContactSet hs hs' hu huv)).mp
    (ae_fullDensityAt μ (hopfLaxContactSet s u v))
  have hr := (lipschitzOnWith_hopfLaxContactGradient hs hs' hu huv).ae_differentiableWithinAt_of_mem (μ := μ)
  have both := hd.and hr
  apply measure_mono_null _ (ae_iff.mp both)
  exact fun _ hx h ↦ hx.2 ⟨⟨hx.1, h.1 hx.1⟩, h.2 hx.1⟩

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- On (4.57), the canonical within-derivative represents the contact differential. -/
theorem hasFDerivWithinAt_hopfLaxContactGradient {s : ℝ} {u v : E → EReal} {x : E}
    (hx : x ∈ hopfLaxDifferentiabilitySet μ s u v) :
    HasFDerivWithinAt (hopfLaxContactGradient s u) (hopfLaxContactDifferential s u v x)
      (hopfLaxContactSet s u v) x :=
  hx.2.hasFDerivWithinAt

end EVIPaper
