module

public import GradientFlows.Ch7.WassersteinStability
public import GradientFlows.Ch5.WeakHilbertConvergence

/-!
# Transport under measurable equivalences and weak Hilbert convergence

The narrow lower semicontinuity argument for AGS, *Gradient Flows*, second edition (2008),
Lemma 7.1.4, p. 154. Written by codex.
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace Topology Filter
open scoped ENNReal

namespace GradientFlows

section Map

variable {X Y X' Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [MeasurableSpace X'] [MeasurableSpace Y']

/-- Mapping both coordinates of a plan maps each marginal by the corresponding function. -/
theorem map_prodMap_mem_transportPlans {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}
    {γ : ProbabilityMeasure (X × Y)} (hγ : γ ∈ transportPlans μ ν)
    {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g) :
    γ.map (Prod.map f g) ∈ transportPlans (μ.map f) (ν.map g) := by
  constructor
  · change ((γ : Measure (X × Y)).map (fun z ↦ ((f ∘ Prod.fst) z, (g ∘ Prod.snd) z))).fst = (μ : Measure X).map f
    rw [Measure.fst_map_prodMk (hf.comp measurable_fst) (hg.comp measurable_snd), ← hγ.1,
      Measure.fst, Measure.map_map hf measurable_fst]
  · change ((γ : Measure (X × Y)).map (fun z ↦ ((f ∘ Prod.fst) z, (g ∘ Prod.snd) z))).snd = (ν : Measure Y).map g
    rw [Measure.snd_map_prodMk (hf.comp measurable_fst) (hg.comp measurable_snd), ← hγ.2,
      Measure.snd, Measure.map_map hg measurable_snd]

/-- Transporting the marginals by measurable maps can only lower the optimal cost compared
with the cost pulled back to the original spaces. -/
theorem kantorovichCost_map_le {f : X → X'} {g : Y → Y'} (hf : Measurable f) (hg : Measurable g)
    {c : X' × Y' → ℝ≥0∞} (hc : Measurable c) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    kantorovichCost c (μ.map f) (ν.map g) ≤ kantorovichCost (c ∘ Prod.map f g) μ ν := by
  refine le_iInf₂ fun γ hγ ↦ (kantorovichCost_le_planCost (map_prodMap_mem_transportPlans hγ hf hg)).trans ?_
  rw [planCost, ProbabilityMeasure.toMeasure_map, lintegral_map hc (hf.prodMap hg)]
  rfl

private theorem prob_map_measurableEquiv_symm (e : X ≃ᵐ X') (μ : ProbabilityMeasure X) :
    (μ.map e).map e.symm = μ := by
  apply Subtype.ext
  change ((μ : Measure X).map e).map e.symm = μ
  rw [Measure.map_map e.symm.measurable e.measurable, e.symm_comp_self, Measure.map_id]

/-- Borel isomorphisms preserve the minimum for the pulled-back cost. -/
theorem kantorovichCost_map_measurableEquiv (e : X ≃ᵐ X') (v : Y ≃ᵐ Y')
    {c : X' × Y' → ℝ≥0∞} (hc : Measurable c) (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    kantorovichCost c (μ.map e) (ν.map v) = kantorovichCost (c ∘ Prod.map e v) μ ν := by
  refine le_antisymm (kantorovichCost_map_le e.measurable v.measurable hc μ ν) ?_
  have H := kantorovichCost_map_le e.symm.measurable v.symm.measurable
    (hc.comp (e.measurable.prodMap v.measurable)) (μ.map e) (ν.map v)
  rw [prob_map_measurableEquiv_symm, prob_map_measurableEquiv_symm] at H
  exact H.trans_eq (by congr 1; ext z; simp [Function.comp_def, Prod.map])

end Map

namespace WeakNormData

variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [SeparableSpace E] [MeasurableSpace E] [BorelSpace E] (d : WeakNormData ι E)
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

/-- The weighted weak-norm model of a separable Hilbert space is a Radon space. -/
theorem radonSpace_weakNorm : RadonSpace (WeakNormSpace d) := by
  intro m hm s hs r hr
  let μ := d.ofWeakNormProb (⟨m, hm⟩ : ProbabilityMeasure (WeakNormSpace d))
  have hmap : (μ : Measure E).map d.toWeakNormCLM = m :=
    congrArg ProbabilityMeasure.toMeasure (d.toWeakNormProb_ofWeakNormProb ⟨m, hm⟩)
  have he := d.toWeakNormCLM.continuous.measurable
  rw [← hmap, Measure.map_apply he hs] at hr
  obtain ⟨K, hKs, hK, hrK⟩ := radonSpace_of_polishSpace (μ : Measure E) inferInstance (he hs) r hr
  refine ⟨d.toWeakNormCLM '' K, image_subset_iff.2 hKs, hK.image d.toWeakNormCLM.continuous, ?_⟩
  rwa [← hmap, Measure.map_apply he (hK.image d.toWeakNormCLM.continuous).isClosed.measurableSet,
    preimage_image_eq _ d.toWeakNormCLM_injective]

omit [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)] in
/-- The original norm is lower semicontinuous for the weighted weak norm, since its balls
are compact in that topology. -/
theorem lowerSemicontinuous_strongNorm :
    LowerSemicontinuous (fun w : WeakNormSpace d ↦ ‖w.val‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro R
  convert d.isClosed_closedBall_weakNorm 0 R using 1
  ext w
  constructor
  · intro h
    exact ⟨w.val, mem_closedBall_zero_iff.2 h, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.1 hx

/-- AGS 7.1.4, (7.1.11). Narrow convergence in the weighted weak Hilbert topology gives
lower semicontinuity of the transportation distance for the original Hilbert norm.
The weak tightness and marginal moment assumptions can be omitted. -/
theorem wasserstein_le_liminf_weak {p : ℝ} (hp : 0 ≤ p) {μ ν : ProbabilityMeasure E}
    {μs νs : ℕ → ProbabilityMeasure E}
    (hμ : Tendsto (d.toWeakNormProb ∘ μs) atTop (𝓝 (d.toWeakNormProb μ)))
    (hν : Tendsto (d.toWeakNormProb ∘ νs) atTop (𝓝 (d.toWeakNormProb ν))) :
    wasserstein p μ ν ≤ liminf (fun n ↦ wasserstein p (μs n) (νs n)) atTop := by
  let c := fun z : WeakNormSpace d × WeakNormSpace d ↦ (ENNReal.ofReal ‖z.1.val - z.2.val‖) ^ p
  have hn : LowerSemicontinuous (fun z : WeakNormSpace d × WeakNormSpace d ↦ ‖z.1.val - z.2.val‖) :=
    fun z b hb ↦ (continuous_fst.sub continuous_snd).continuousAt.tendsto.eventually
      (d.lowerSemicontinuous_strongNorm (z.1 - z.2) b hb)
  have hc : LowerSemicontinuous c :=
    ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
      (ENNReal.continuous_ofReal.comp_lowerSemicontinuous hn (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h))
      (fun _ _ h ↦ ENNReal.rpow_le_rpow h hp)
  have H := ENNReal.continuous_rpow_const.comp_lowerSemicontinuous
    (lowerSemicontinuous_kantorovichCost d.radonSpace_weakNorm d.radonSpace_weakNorm hc)
    (fun _ _ h ↦ ENNReal.rpow_le_rpow h (one_div_nonneg.2 hp))
  have he (α β : ProbabilityMeasure E) :
      kantorovichCost c (d.toWeakNormProb α) (d.toWeakNormProb β) = wassersteinPow p α β := by
    change kantorovichCost c (α.map d.measurableEquiv) (β.map d.measurableEquiv) = _
    rw [kantorovichCost_map_measurableEquiv _ _ hc.measurable]
    apply congrArg (fun g ↦ kantorovichCost g α β)
    funext z
    simp [c, distPowCost, edist_dist, dist_eq_norm]
    rfl
  have h := ennreal_le_liminf_of_lowerSemicontinuous H (hμ.prodMk_nhds hν)
  change kantorovichCost c (d.toWeakNormProb μ) (d.toWeakNormProb ν) ^ (1 / p) ≤
    liminf (fun n ↦ kantorovichCost c (d.toWeakNormProb (μs n)) (d.toWeakNormProb (νs n)) ^ (1 / p)) atTop at h
  simpa only [he, wasserstein] using h

end WeakNormData

end GradientFlows
