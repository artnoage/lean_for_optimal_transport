module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by codex. -/

public import GradientFlows.Ch5.VectorFields
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Conditional velocities

Given a random position and velocity, disintegrate their joint law over the position
and take the mean velocity on each fibre. This construction applies both to projections
in AGS Lemma 8.3.2 and to random perturbations of positions in Proposition 8.3.3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace
open scoped ENNReal RealInnerProductSpace

namespace GradientFlows

variable {Ω X : Type*} [MeasurableSpace Ω] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X] [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]

/-- Conditional mean of the velocity `v` given the observed position `T`. -/
noncomputable def conditionalVelocity (ρ : ProbabilityMeasure Ω) (T v : Ω → X) : X → X :=
  barycentricProjection (ρ.map (fun ω ↦ (T ω, v ω)))

theorem measurable_conditionalVelocity (ρ : ProbabilityMeasure Ω) (T v : Ω → X) :
    Measurable (conditionalVelocity ρ T v) :=
  measurable_barycentricProjection _

/-- In a standard Borel source, the same field is the integral of the original velocity
against the conditional law of the source point. -/
theorem conditionalVelocity_ae_eq_integral [StandardBorelSpace Ω] [Nonempty Ω]
    {ρ : ProbabilityMeasure Ω} {T v : Ω → X} (hT : AEMeasurable T (ρ : Measure Ω))
    (hv : Measurable v) : conditionalVelocity ρ T v =ᵐ[(ρ.map T : Measure X)]
      fun x ↦ ∫ ω, v ω ∂condDistrib id T (ρ : Measure Ω) x := by
  have he := condDistrib_comp (Y := (id : Ω → Ω)) hT aemeasurable_id hv
  filter_upwards [he] with x hx
  change (∫ y : X, y ∂((ρ : Measure Ω).map fun ω ↦ (T ω, v ω)).condKernel x) = _
  rw [← condDistrib, show v = v ∘ id from rfl, hx, Kernel.map_apply _ hv]
  exact integral_map hv.aemeasurable (f := fun y : X ↦ y) stronglyMeasurable_id.aestronglyMeasurable

/-- Averaging on the fibres contracts every finite spatial moment of order at least one. -/
theorem lintegral_conditionalVelocity_le {ρ : ProbabilityMeasure Ω} {T v : Ω → X}
    (hT : AEMeasurable T (ρ : Measure Ω)) (hv : AEMeasurable v (ρ : Measure Ω))
    {p : ℝ} (hp : 1 ≤ p) (hfin : (∫⁻ ω, ‖v ω‖ₑ ^ p ∂(ρ : Measure Ω)) ≠ ∞) :
    ∫⁻ x, ‖conditionalVelocity ρ T v x‖ₑ ^ p ∂(ρ.map T : Measure X) ≤
      ∫⁻ ω, ‖v ω‖ₑ ^ p ∂(ρ : Measure Ω) := by
  let γ := ρ.map (fun ω ↦ (T ω, v ω))
  have hfst : (γ : Measure (X × X)).fst = (ρ.map T : Measure X) :=
    Measure.fst_map_prodMk₀ hT hv
  have hmom : ∫⁻ z, ‖z.2‖ₑ ^ p ∂(γ : Measure (X × X)) =
      ∫⁻ ω, ‖v ω‖ₑ ^ p ∂(ρ : Measure Ω) :=
    lintegral_map' (measurable_snd.enorm.pow_const p).aemeasurable (hT.prodMk hv)
  rw [← hmom, ← hfst]
  exact lintegral_norm_rpow_barycentricProjection_le hp (hmom.trans_ne hfin)

/-- Testing a conditional mean against a bounded Borel vector field reproduces the joint
position-velocity pairing. The test vector may vary with the position. -/
theorem integral_inner_conditionalVelocity {ρ : ProbabilityMeasure Ω} {T v : Ω → X}
    (hT : AEMeasurable T (ρ : Measure Ω)) (hv : Integrable v (ρ : Measure Ω))
    {ζ : X → X} (hζ : Measurable ζ) {C : ℝ} (hb : ∀ x, ‖ζ x‖ ≤ C) :
    ∫ x, ⟪ζ x, conditionalVelocity ρ T v x⟫ ∂(ρ.map T : Measure X) =
      ∫ ω, ⟪ζ (T ω), v ω⟫ ∂(ρ : Measure Ω) := by
  let γ := ρ.map (fun ω ↦ (T ω, v ω))
  have hpair := hT.prodMk hv.aemeasurable
  have hfst : (γ : Measure (X × X)).fst = (ρ.map T : Measure X) :=
    Measure.fst_map_prodMk₀ hT hv.aemeasurable
  have hsnd : Integrable (Prod.snd : X × X → X) (γ : Measure (X × X)) :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hpair).2 hv
  have hm : StronglyMeasurable (fun z : X × X ↦ ⟪ζ z.1, z.2⟫) :=
    ((hζ.comp measurable_fst).inner measurable_snd).stronglyMeasurable
  have hint : Integrable (fun z : X × X ↦ ⟪ζ z.1, z.2⟫) (γ : Measure (X × X)) := by
    refine (hsnd.norm.const_mul C).mono' hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hb z.1) (norm_nonneg _))
  have hdis := (γ : Measure (X × X)).disintegrate (γ : Measure (X × X)).condKernel
  have hint' : Integrable (fun z : X × X ↦ ⟪ζ z.1, z.2⟫)
      ((γ : Measure (X × X)).fst ⊗ₘ (γ : Measure (X × X)).condKernel) := by rwa [hdis]
  have hcp := Measure.integral_compProd hint'
  rw [← hfst, ← integral_map hpair hm.aestronglyMeasurable]
  change _ = ∫ z, ⟪ζ z.1, z.2⟫ ∂(γ : Measure (X × X))
  conv_rhs => rw [← hdis, hcp]
  refine integral_congr_ae ?_
  filter_upwards [ae_integrable_condKernel_of_integrable_snd hsnd] with x hx
  exact (integral_inner hx (ζ x)).symm

omit [SeparableSpace X] [BorelSpace X] in
/-- Bounded Borel test fields distinguish integrable vector fields up to null sets. -/
theorem ae_eq_of_integral_inner_eq {μ : Measure X} {v w : X → X}
    (hv : Integrable v μ) (hw : Integrable w μ)
    (h : ∀ (ζ : X → X), Measurable ζ → (∃ C : ℝ, ∀ x, ‖ζ x‖ ≤ C) →
      ∫ x, ⟪ζ x, v x⟫ ∂μ = ∫ x, ⟪ζ x, w x⟫ ∂μ) : v =ᵐ[μ] w := by
  classical
  apply Integrable.ae_eq_of_forall_setIntegral_eq v w hv hw
  intro s hs _
  apply ext_inner_left ℝ
  intro y
  rw [← integral_inner hv.restrict, ← integral_inner hw.restrict]
  have he (f : X → X) : ∫ x, ⟪s.indicator (fun _ ↦ y) x, f x⟫ ∂μ =
      ∫ x in s, ⟪y, f x⟫ ∂μ := by
    rw [← integral_indicator hs]
    exact integral_congr_ae (.of_forall fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
  rw [← he v, ← he w]
  refine h _ (measurable_const.indicator hs) ⟨‖y‖, fun x ↦ ?_⟩
  by_cases hx : x ∈ s <;> simp [hx]

end GradientFlows
