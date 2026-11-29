module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.NoUphillPlan

/-! codex. Pulling a clipped cosine growth bound on a cone graph back to
the source, including arbitrary map representatives at zero growth. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone ConeCoordinates
open scoped NNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- A radius bound on a Monge graph gives the two clipped-cosine inequalities
on the base and the strict cutoff wherever the growth is positive. -/
theorem IsOptimalMongePair.growth_of_halfConeGraph {μ ν : FiniteMeasure X} {T : X → X}
    {q : X → ℝ≥0} {k : ℝ} (hpair : IsOptimalMongePair μ ν T q) (hk : 0 ≤ k)
    (hg : ∀ᵐ z ∂(halfConeGraph μ T q).toMeasure, radius z.2 ≤ k * radius z.1 ∧
      (0 < radius z.2 → z ∈ ConePair.shortPairs X) ∧
      ∀ o : X, radius z.2 ≤ k * (radius z.1 *
        hopfLaxCos (dist (baseWithDefault o z.1) (baseWithDefault o z.2)))) :
    ∀ᵐ x ∂μ.toMeasure, (q x : ℝ) ≤ k * hopfLaxCos (dist x (T x)) ∧
      k * hopfLaxCos (dist x (T x)) ≤ k ∧ (0 < q x → dist x (T x) < Real.pi / 2) := by
  have hmap : AEMeasurable (fun x ↦ (unitLift x, project (T x, q x))) μ.toMeasure :=
    measurable_unitLift.aemeasurable.prodMk (measurable_project.comp_aemeasurable
      (hpair.aemeasurable_target.prodMk hpair.aemeasurable_growth))
  have hpull := ae_of_ae_map hmap hg
  filter_upwards [hpull] with x hx
  have hupper : k * hopfLaxCos (dist x (T x)) ≤ k :=
    mul_le_of_le_one_right hk (hopfLaxCos_le_one _)
  by_cases hq : 0 < q x
  · have hnear := hx.2.1
    have hc := hx.2.2 x
    have hr : 0 < (q x : ℝ) := hq
    change radius (scale (q x) (positive (T x, ⟨1, zero_lt_one⟩))) ≤ k *
      (radius (unitLift x) * hopfLaxCos (dist x
        (baseWithDefault x (scale (q x) (positive (T x, ⟨1, zero_lt_one⟩)))))) at hc
    change 0 < radius (scale (q x) (positive (T x, ⟨1, zero_lt_one⟩))) →
      (positive (x, ⟨1, zero_lt_one⟩), scale (q x) (positive (T x, ⟨1, zero_lt_one⟩))) ∈
        ConePair.shortPairs X at hnear
    rw [scale_positive hr] at hnear hc
    simp only [radius_positive, radius_unitLift, mul_one, one_mul] at hc hnear
    exact ⟨hc, hupper, fun _ ↦ (ConePair.positive_mem_shortPairs_iff _ _).mp (hnear hr)⟩
  · have hz : q x = 0 := le_antisymm (le_of_not_gt hq) bot_le
    refine ⟨?_, hupper, fun hp ↦ (hq hp).elim⟩
    rw [hz, NNReal.coe_zero]
    exact mul_nonneg hk (hopfLaxCos_nonneg dist_nonneg)

end EVIPaper.LogEntropyTransport
