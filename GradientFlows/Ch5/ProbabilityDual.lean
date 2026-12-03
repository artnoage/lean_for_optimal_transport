module

public import GradientFlows.Ch5.ConvexHull

/-!
# The real weak-star embedding of probability measures

AGS, *Gradient Flows*, second edition (2008), Remark 5.1.2, p. 107.
Integration identifies probability measures with a convex subset of the dual unit ball of
bounded continuous real-valued functions. Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Filter Topology Set BoundedContinuousFunction

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [OpensMeasurableSpace X] in
private theorem norm_integral_boundedContinuous_le (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    ‖∫ x, f x ∂μ.toMeasure‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := f)
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

/-- Integration against a probability law as an element of the real weak-star dual of `C_b(X)`. -/
noncomputable def probabilityWeakDual (μ : ProbabilityMeasure X) : WeakDual ℝ (X →ᵇ ℝ) :=
  let L : (X →ᵇ ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∫ x, f x ∂μ.toMeasure
      map_add' := fun f g => integral_add (f.integrable _) (g.integrable _)
      map_smul' := fun c f => integral_const_mul c _ }
  StrongDual.toWeakDual (L.mkContinuous 1 fun f => by simpa [L] using norm_integral_boundedContinuous_le μ f)

@[simp] theorem probabilityWeakDual_apply (μ : ProbabilityMeasure X) (f : X →ᵇ ℝ) :
    probabilityWeakDual μ f = ∫ x, f x ∂μ.toMeasure := rfl

/-- The probability functionals belong to the closed unit ball of the operator norm. -/
theorem probabilityWeakDual_norm_le_one (μ : ProbabilityMeasure X) :
    ‖(probabilityWeakDual μ).toStrongDual‖ ≤ 1 :=
  (probabilityWeakDual μ).toStrongDual.opNorm_le_bound zero_le_one fun f => by
    simpa using norm_integral_boundedContinuous_le μ f

/-- The range of the probability functionals in the real weak-star dual is convex. -/
theorem convex_range_probabilityWeakDual :
    Convex ℝ (Set.range (probabilityWeakDual (X := X))) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
  let ρ := ENNReal.ofReal a • μ.toMeasure + ENNReal.ofReal b • ν.toMeasure
  have hρ : IsProbabilityMeasure ρ := ⟨by
    simp [ρ, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add ha hb, hab]⟩
  refine ⟨⟨ρ, hρ⟩, ?_⟩
  apply DFunLike.ext
  intro f
  change (∫ x, f x ∂ρ) = a * (∫ x, f x ∂μ.toMeasure) + b * ∫ x, f x ∂ν.toMeasure
  rw [integral_add_measure ((f.integrable _).smul_measure ENNReal.ofReal_ne_top)
    ((f.integrable _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
    integral_smul_measure, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

/-- Narrow convergence is exactly the topology inherited from the real weak-star dual. -/
theorem isEmbedding_probabilityWeakDual [T2Space (ProbabilityMeasure X)] :
    Topology.IsEmbedding (probabilityWeakDual (X := X)) := by
  have hc : Continuous (probabilityWeakDual (X := X)) :=
    WeakDual.continuous_of_continuous_eval fun f => ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  refine ⟨Topology.isInducing_iff_nhds.mpr (fun μ => ?_), fun μ ν h => ?_⟩
  · refine le_antisymm (hc.tendsto μ).le_comap (tendsto_id'.mp ?_)
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    exact (WeakDual.eval_continuous f).continuousAt.tendsto.comp tendsto_comap
  · apply tendsto_nhds_unique (l := (atTop : Filter ℕ)) (f := fun _ => μ) tendsto_const_nhds
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have he := congrArg (fun L : WeakDual ℝ (X →ᵇ ℝ) => L f) h
    change Tendsto (fun _ : ℕ => probabilityWeakDual μ f) atTop (𝓝 (probabilityWeakDual ν f))
    rw [he]
    exact tendsto_const_nhds

end GradientFlows
