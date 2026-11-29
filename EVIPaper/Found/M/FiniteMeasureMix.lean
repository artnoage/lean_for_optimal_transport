module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-! Author: codex. Mixing finite measures with a constant-density reference. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Give the reference measure weight `δ` in a mixture of two finite measures. -/
noncomputable def finiteMeasureMix (δ : ℝ≥0) (μ ν : FiniteMeasure X) : FiniteMeasure X :=
  (1 - δ) • μ + δ • ν

/-- A finite measure whose density with respect to `m` is the constant `c`. -/
noncomputable def constantDensityFiniteMeasure (c : ℝ≥0) (m : Measure X) [IsFiniteMeasure m] :
    FiniteMeasure X :=
  ⟨c • m, inferInstance⟩

theorem finiteMeasureMix_constant_toMeasure (δ : ℝ≥0) (μ : FiniteMeasure X) (c : ℝ≥0)
    (m : Measure X) [IsFiniteMeasure m] :
    (finiteMeasureMix δ μ (constantDensityFiniteMeasure c m)).toMeasure =
      (1 - δ) • μ.toMeasure + (δ * c) • m := by
  change (1 - δ) • μ.toMeasure + δ • c • m = _
  rw [smul_smul]

/-- A convex combination of two probability measures has total mass one. -/
theorem finiteMeasureMix_mass_one {δ : ℝ≥0} {μ ν : FiniteMeasure X} (hδ : δ ≤ 1)
    (hμ : μ.mass = 1) (hν : ν.mass = 1) : (finiteMeasureMix δ μ ν).mass = 1 := by
  change μ univ = 1 at hμ
  change ν univ = 1 at hν
  simpa [finiteMeasureMix, FiniteMeasure.mass, hμ, hν] using
    tsub_add_cancel_of_le hδ

/-- A mixture whose reference weight tends to zero has the same narrow limit as its input. -/
theorem tendsto_finiteMeasureMix [TopologicalSpace X] [OpensMeasurableSpace X]
    {ι : Type*} {l : Filter ι} {δ : ι → ℝ≥0} {μs : ι → FiniteMeasure X}
    {μ : FiniteMeasure X} (ν : FiniteMeasure X) (hδ : Tendsto δ l (𝓝 0))
    (hμ : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ finiteMeasureMix (δ i) (μs i) ν) l (𝓝 μ) := by
  have hweight := (tendsto_const_nhds (x := (1 : ℝ≥0))).sub hδ
  simpa [finiteMeasureMix] using (hweight.smul hμ).add (hδ.smul (tendsto_const_nhds (x := ν)))

/-- Constant density normalizing a finite reference measure to unit mass. -/
noncomputable def referenceProbabilityDensity (m : Measure X) : ℝ≥0 := (m univ).toNNReal⁻¹

theorem referenceProbabilityDensity_pos (m : Measure X) [IsFiniteMeasure m] (hm : m univ ≠ 0) :
    0 < referenceProbabilityDensity m :=
  inv_pos.mpr (ENNReal.toNNReal_pos hm (measure_ne_top _ _))

theorem coe_referenceProbabilityDensity (m : Measure X) :
    (referenceProbabilityDensity m : ℝ) = (m.real univ)⁻¹ := by
  rw [referenceProbabilityDensity, NNReal.coe_inv]
  rfl

theorem constantDensityFiniteMeasure_reference_mass_one (m : Measure X) [IsFiniteMeasure m]
    (hm : m univ ≠ 0) : (constantDensityFiniteMeasure (referenceProbabilityDensity m) m).mass = 1 := by
  simp [constantDensityFiniteMeasure, referenceProbabilityDensity, FiniteMeasure.mass,
    (ENNReal.toNNReal_pos hm (measure_ne_top _ _)).ne']

end EVIPaper
