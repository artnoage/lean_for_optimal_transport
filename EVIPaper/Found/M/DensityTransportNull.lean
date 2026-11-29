module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.TransportGrowth

/-! codex. Pulling target null sets back along a transport–growth pair whose
radius is positive on the source set in question. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set Filter
open scoped NNReal ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {T : X → Y} {q : X → ℝ≥0}

/-- A property of almost every target holds along the map at almost every source
with positive radius. The property itself can be arbitrary. -/
theorem transportGrowthMeasure_ae_pullback (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ T q = ν) {P : Y → Prop} (hP : ∀ᵐ y ∂ν, P y) :
    ∀ᵐ x ∂μ, q x ≠ 0 → P (T x) := by
  subst ν
  have he := (ae_withDensity_iff (hq.coe_nnreal_ennreal.pow_const 2)).mp
    (ae_of_ae_map hT.aemeasurable hP)
  filter_upwards [he] with x hx hqpos
  exact hx (pow_ne_zero 2 (ENNReal.coe_ne_zero.mpr hqpos))

/-- A null image forces the original set to be null when its radii are positive.
Both sets are measured by outer measure, so arbitrary source sets are allowed. -/
theorem measure_eq_zero_of_transportGrowth_image_eq_zero (hT : Measurable T) (hq : Measurable q)
    (hpush : transportGrowthMeasure μ T q = ν) {S : Set X} (hpos : ∀ x ∈ S, q x ≠ 0)
    (hnull : ν (T '' S) = 0) : μ S = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  apply (transportGrowthMeasure_ae_pullback hT hq hpush
    (measure_eq_zero_iff_ae_notMem.mp hnull)).mono
  exact fun x hx hxs ↦ hx (hpos x hxs) (mem_image_of_mem T hxs)

end EVIPaper
