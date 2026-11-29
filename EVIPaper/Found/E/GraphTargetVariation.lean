module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.TargetRadiusCompetitor

/-! codex. A Borel restriction of a transport–growth graph corresponds to a Borel
source restriction, even when the supplied graph coordinates are only measurable
for the completed source measure. Both the weighted target and its squared-radius
mass are identified with the expressions in the printed SHK growth hypothesis. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set PhysicalCone ConeCoordinates
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] {T : X → X} {q : X → ℝ≥0}

private theorem halfConeGraph_target_of_measurable (μ : FiniteMeasure X)
    (hT : Measurable T) (hq : Measurable q) :
    homogeneousMarginalAt 1 (halfConeGraph μ T q) = transportGrowthMeasure μ.toMeasure T q := by
  have hgraph : Measurable (fun x : X ↦ (unitLift x, project (T x, q x))) :=
    measurable_unitLift.prodMk (measurable_project.comp (hT.prodMk hq))
  rw [homogeneousMarginalAt_second, FinitePlan.second, halfConeGraph,
    FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_map, Measure.map_map measurable_snd hgraph]
  change homogeneousMarginal (μ.toMeasure.map (project ∘ (fun x ↦ (T x, q x)))) = _
  rw [← Measure.map_map measurable_project (hT.prodMk hq), homogeneousMarginal_project,
    radialMarginal_transportGrowthMeasure μ.toMeasure hT hq]

/-- The second homogeneous marginal of the original graph equals the weighted
image under source-almost-everywhere measurable representatives. -/
theorem halfConeGraph_target_eq_transportGrowthMeasure (μ : FiniteMeasure X)
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure) :
    homogeneousMarginalAt 1 (halfConeGraph μ T q) = transportGrowthMeasure μ.toMeasure T q := by
  rw [halfConeGraph_congr_ae hT.ae_eq_mk hq.ae_eq_mk,
    halfConeGraph_target_of_measurable μ hT.measurable_mk hq.measurable_mk]
  exact (transportGrowthMeasure_congr_ae hT.ae_eq_mk hq.ae_eq_mk).symm

/-- Pulling a Borel cone event back by Borel representatives gives a Borel source
event. The equalities are stated for the original maps, including their zero-growth set. -/
theorem exists_restrict_halfConeGraph_eq_weightedImage (μ : FiniteMeasure X)
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ B : Set X, MeasurableSet B ∧
      (halfConeGraph μ T q).restrict A = halfConeGraph (μ.restrict B) T q ∧
      homogeneousMarginalAt 1 ((halfConeGraph μ T q).restrict A) =
        transportGrowthMeasure (μ.toMeasure.restrict B) T q := by
  let S := hT.mk T
  let p := hq.mk q
  let g (x : X) := (unitLift x, project (S x, p x))
  let B := g ⁻¹' A
  have hg : Measurable g :=
    measurable_unitLift.prodMk (measurable_project.comp (hT.measurable_mk.prodMk hq.measurable_mk))
  have hrestr : (halfConeGraph μ T q).restrict A = halfConeGraph (μ.restrict B) T q := by
    calc
      _ = (halfConeGraph μ S p).restrict A :=
        congrArg (fun P : FiniteMeasure (PhysicalCone X × PhysicalCone X) ↦ P.restrict A)
          (halfConeGraph_congr_ae hT.ae_eq_mk hq.ae_eq_mk)
      _ = halfConeGraph (μ.restrict B) S p :=
        FiniteMeasure.toMeasure_injective (Measure.restrict_map hg hA)
      _ = _ := (halfConeGraph_congr_ae (μ := μ.restrict B) (hT.ae_eq_mk.filter_mono ae_restrict_le)
        (hq.ae_eq_mk.filter_mono ae_restrict_le)).symm
  refine ⟨B, hg hA, hrestr, ?_⟩
  rw [hrestr]
  exact halfConeGraph_target_eq_transportGrowthMeasure (μ.restrict B) hT.restrict hq.restrict

/-- The squared-radius integral of a transport–growth graph is the squared-growth
integral on its source. -/
theorem halfConeGraph_integral_target_radius_sq (μ : FiniteMeasure X)
    (hT : AEMeasurable T μ.toMeasure) (hq : AEMeasurable q μ.toMeasure) :
    (∫ z, radius z.2 ^ 2 ∂(halfConeGraph μ T q).toMeasure) =
      ∫ x, (q x : ℝ) ^ 2 ∂μ.toMeasure := by
  have hg : AEMeasurable (fun x : X ↦ (unitLift x, project (T x, q x))) μ.toMeasure :=
    measurable_unitLift.aemeasurable.prodMk (measurable_project.comp_aemeasurable (hT.prodMk hq))
  have hf : Measurable (fun z : PhysicalCone X × PhysicalCone X ↦ radius z.2 ^ 2) :=
    (measurable_radius.comp measurable_snd).pow_const 2
  rw [halfConeGraph, FiniteMeasure.toMeasure_map, integral_map hg hf.aestronglyMeasurable]
  simp only [project, radius_scale (NNReal.coe_nonneg _), radius_unitLift, mul_one]

variable [Dist X]

/-- The target measure and the angular mass of every cone event of an actual
optimal transport–growth pair have the source-set formulas from Lemma 7.3. -/
theorem IsOptimalMongePair.exists_source_target_variation {μ ν : FiniteMeasure X}
    (h : IsOptimalMongePair μ ν T q)
    {A : Set (PhysicalCone X × PhysicalCone X)} (hA : MeasurableSet A) :
    ∃ B : Set X, MeasurableSet B ∧
      (halfConeGraph μ T q).restrict A = halfConeGraph (μ.restrict B) T q ∧
      homogeneousMarginalAt 1 ((halfConeGraph μ T q).restrict A) =
        transportGrowthMeasure (μ.toMeasure.restrict B) T q ∧
      (∫ z in A, radius z.2 ^ 2 ∂(halfConeGraph μ T q).toMeasure) =
        ∫ x in B, (q x : ℝ) ^ 2 ∂μ.toMeasure := by
  obtain ⟨B, hB, he, htarget⟩ := exists_restrict_halfConeGraph_eq_weightedImage μ
    h.aemeasurable_target h.aemeasurable_growth hA
  refine ⟨B, hB, he, htarget, ?_⟩
  rw [← FiniteMeasure.restrict_measure_eq, he]
  exact halfConeGraph_integral_target_radius_sq (μ.restrict B) h.aemeasurable_target.restrict
    h.aemeasurable_growth.restrict

end EVIPaper.LogEntropyTransport
