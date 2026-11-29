module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETMongeProblem
public import EVIPaper.Found.E.Subdomain
public import EVIPaper.Found.M.DensityTransportNull

/-! codex. Restriction of a Borel optimal transport–growth pair to its subdomain. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped NNReal ENNReal

variable {V : Type*} [MeasurableSpace V] [MetricSpace V] {K : Set V}

/-- If the extensions of both endpoints admit Borel optimal maps, the original endpoints
admit Borel optimal maps for the intrinsic cost. The ambient target belongs to the body
almost everywhere on the part of the source with nonzero growth. -/
theorem IsOptimalMongePair.exists_subtype (hK : MeasurableSet K) (hne : K.Nonempty)
    {μ ν : FiniteMeasure K} {T : V → V} {q : V → ℝ≥0} (hT : Measurable T) (hq : Measurable q)
    (h : IsOptimalMongePair (μ.map Subtype.val) (ν.map Subtype.val) T q) :
    ∃ (S : K → K) (p : K → ℝ≥0), Measurable S ∧ Measurable p ∧ IsOptimalMongePair μ ν S p := by
  obtain ⟨r, hr, hfix⟩ := hK.exists_measurable_proj hne
  let S : K → K := fun x ↦ r (T x)
  let p : K → ℝ≥0 := fun x ↦ q x
  have hS : Measurable S := hr.comp (hT.comp measurable_subtype_coe)
  have hp : Measurable p := hq.comp measurable_subtype_coe
  have hemb := MeasurableEmbedding.subtype_coe hK
  refine ⟨S, p, hS, hp, hS.aemeasurable, hp.aemeasurable, ?_, ?_⟩
  · apply Measure.ext_of_lintegral
    intro φ hφ
    have H := lintegral_transportGrowthMeasure (μ.map Subtype.val).toMeasure hT hq (hφ.comp hr)
    rw [h.weightedImage, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map,
      hemb.lintegral_map, hemb.lintegral_map] at H
    rw [lintegral_transportGrowthMeasure μ.toMeasure hS hp hφ]
    simpa only [Function.comp_apply, hfix] using H.symm
  · have hg : ∀ᵐ y ∂(ν.map Subtype.val).toMeasure, y ∈ K :=
      hemb.ae_map_iff.mpr (.of_forall fun y ↦ y.property)
    have hmem := ae_of_ae_map (μ := μ.toMeasure) measurable_subtype_coe.aemeasurable
      (transportGrowthMeasure_ae_pullback hT hq h.weightedImage hg)
    change mongeCost μ S p = hkDistance (⟨μ⟩ : HKMeasure K) ⟨ν⟩ ^ 2
    rw [← hkDistance_extend hK]
    change mongeCost μ S p = hkDistance ⟨μ.map Subtype.val⟩ ⟨ν.map Subtype.val⟩ ^ 2
    rw [← h.cost_eq, mongeCost, mongeCost, FiniteMeasure.toMeasure_map, hemb.integral_map]
    apply integral_congr_ae
    filter_upwards [hmem] with x hx
    by_cases hz : q x = 0
    · simp [p, hz]
    · have hrx : (r (T x) : V) = T x :=
        congrArg Subtype.val (hfix ⟨T x, hx hz⟩)
      change 1 + (q x : ℝ) ^ 2 - 2 * (q x : ℝ) * hopfLaxCos (dist (x : V) (r (T x) : V)) = _
      rw [hrx]

end EVIPaper.LogEntropyTransport
