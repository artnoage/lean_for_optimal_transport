module

public import CurvatureSign.Complexes.WassersteinGeodesic
public import GradientFlows.Ch5.Gluing

/-!
# Gluing prescribed particle laws at a common initial position

Two graph marginals turn the usual common-source gluing of transport plans into a
coupling of entire paths. Applying it a second time preserves the initial origin
and all three original path laws simultaneously.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter MeasureTheory GradientFlows

private theorem graph_marginal_readout {X A Ω : Type*}
    [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace A] [MeasurableSpace Ω]
    {m : Measure Ω} {μ : Measure A} {c : Ω → X} {p : Ω → A} {f : A → X}
    (hc : Measurable c) (hp : Measurable p) (hf : Measurable f)
    (joint : m.map (fun v ↦ (c v,p v)) = μ.map (fun a ↦ (f a,a))) :
    m.map p = μ ∧ ∀ᵐ v ∂m, f (p v) = c v := by
  constructor
  · have out := congrArg Measure.snd joint
    change (m.map (fun v ↦ (c v,p v))).snd = (μ.map (fun a ↦ (f a,id a))).snd at out
    rwa [Measure.snd_map_prodMk hc hp, Measure.snd_map_prodMk hf measurable_id, Measure.map_id] at out
  · apply ae_of_ae_map (hc.prodMk hp).aemeasurable (p := fun v ↦ f v.2 = v.1)
    rw [joint]
    exact (ae_map_iff (hf.prodMk measurable_id).aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)).mpr (ae_of_all _ fun _ ↦ rfl)

/-- Two laws with the same measurable observation have a coupling on which the
observations agree almost surely. Compactness of the second factor gives tightness. -/
theorem exists_coupling_equal_readout {X A B : Type*}
    [MeasurableSpace X] [MeasurableEq X] [MeasurableSpace A]
    [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (α : ProbabilityMeasure A) (β : ProbabilityMeasure B) {f : A → X} {g : B → X}
    (hf : Measurable f) (hg : Measurable g) (eq : α.map f = β.map g) :
    ∃ γ : ProbabilityMeasure (A × B), γ.map Prod.fst = α ∧ γ.map Prod.snd = β ∧
      ∀ᵐ z ∂(γ : Measure (A × B)), f z.1 = g z.2 := by
  let L := α.map fun a ↦ (f a,a)
  let R := β.map fun b ↦ (g b,b)
  have heq : L.toMeasure.fst = R.toMeasure.fst := by
    change ((α : Measure A).map (fun a ↦ (f a,id a))).fst = ((β : Measure B).map (fun b ↦ (g b,id b))).fst
    rw [Measure.fst_map_prodMk hf measurable_id, Measure.fst_map_prodMk hg measurable_id]
    exact congrArg ProbabilityMeasure.toMeasure eq
  have tight : IsTightMeasureSet {R.toMeasure.snd} := by
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    exact ⟨univ,isCompact_univ,fun μ _ ↦ by simp⟩
  obtain ⟨ν,hL,hR⟩ := exists_commonSourceGluing_of_tight L R heq tight
  have mL := graph_marginal_readout measurable_fst (measurable_fst.comp measurable_snd) hf hL
  have mR := graph_marginal_readout measurable_fst (measurable_snd.comp measurable_snd) hg hR
  refine ⟨ν.map Prod.snd, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · change ((ν : Measure (X × A × B)).map Prod.snd).map Prod.fst = (α : Measure A)
    rw [Measure.map_map measurable_fst measurable_snd]
    exact mL.1
  · change ((ν : Measure (X × A × B)).map Prod.snd).map Prod.snd = (β : Measure B)
    rw [Measure.map_map measurable_snd measurable_snd]
    exact mR.1
  · apply (ae_map_iff measurable_snd.aemeasurable
      (measurableSet_eq_fun (hf.comp measurable_fst) (hg.comp measurable_snd))).mpr
    filter_upwards [mL.2,mR.2] with z h₁ h₂ using h₁.trans h₂.symm

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (particleGeodesics X)] [BorelSpace (particleGeodesics X)]

/-- A joint law of three *prescribed* particle geodesic laws with exactly the
original laws as full-path marginals and a common initial position almost surely. -/
theorem exists_common_origin_particle_law (α β θ : ProbabilityMeasure (particleGeodesics X))
    (hβ : α.map (particleEval 0) = β.map (particleEval 0))
    (hθ : α.map (particleEval 0) = θ.map (particleEval 0)) :
    ∃ ν : ProbabilityMeasure ((particleGeodesics X × particleGeodesics X) × particleGeodesics X),
      ν.map (fun z ↦ z.1.1) = α ∧ ν.map (fun z ↦ z.1.2) = β ∧ ν.map Prod.snd = θ ∧
      ∀ᵐ z ∂ν.toMeasure, particleEval 0 z.1.1 = particleEval 0 z.1.2 ∧
        particleEval 0 z.1.1 = particleEval 0 z.2 := by
  let : CompactSpace (particleGeodesics X) := isCompact_iff_compactSpace.mp (isCompact_particleGeodesics X)
  let p := particleEval (X := X) 0
  have hp : Measurable p := (continuous_particleEval 0).measurable
  obtain ⟨γ,h₁,h₂,hcommon⟩ := exists_coupling_equal_readout α β hp hp hβ
  have left : γ.map (p ∘ Prod.fst) = θ.map p := by
    rw [← hθ, ← h₁]
    apply Subtype.ext
    exact (Measure.map_map hp measurable_fst).symm
  obtain ⟨ν,hγ,h₃,hcommon'⟩ := exists_coupling_equal_readout γ θ (hp.comp measurable_fst) hp left
  refine ⟨ν,?_,?_,h₃,?_⟩
  · rw [← h₁, ← hγ]
    exact Subtype.ext (Measure.map_map measurable_fst measurable_fst).symm
  · rw [← h₂, ← hγ]
    exact Subtype.ext (Measure.map_map measurable_snd measurable_fst).symm
  · have H : ∀ᵐ z ∂ν.toMeasure, p z.1.1 = p z.1.2 := by
      apply ae_of_ae_map measurable_fst.aemeasurable (p := fun q : particleGeodesics X × particleGeodesics X ↦ p q.1 = p q.2)
      change ∀ᵐ q ∂(ν.map Prod.fst).toMeasure, p q.1 = p q.2
      rw [hγ]
      exact hcommon
    exact H.and hcommon'

/-- A dynamical optimal law represents a specified Wasserstein arm at every time,
with an optimal coupling between its endpoints. -/
def IsParticleLift (ρ : ProbabilityMeasure (particleGeodesics X)) (ξ : ℝ → Wasserstein X 2) : Prop :=
  (∀ t : unitInterval, ρ.map (particleEval t) = (ξ t).toProbabilityMeasure) ∧
  (ρ.map fun p ↦ (particleEval 0 p,particleEval 1 p)) ∈
    optimalPlans (distPowCost 2) (ξ 0).toProbabilityMeasure (ξ 1).toProbabilityMeasure

/-- Under any joint probability law preserving an entire path marginal, its
time marginals and its exact second moment of endpoint speed are preserved. -/
theorem IsParticleLift.marginals_and_speed {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ProbabilityMeasure (particleGeodesics X)} {ξ : ℝ → Wasserstein X 2}
    (lift : IsParticleLift ρ ξ) (ν : ProbabilityMeasure Ω) {p : Ω → particleGeodesics X}
    (hp : Measurable p) (law : ν.map p = ρ) :
    (∀ t : unitInterval, ν.map (fun ω ↦ particleEval t (p ω)) = (ξ t).toProbabilityMeasure) ∧
    dist (ξ 0) (ξ 1)^2 = ∫ ω, dist (particleEval 0 (p ω)) (particleEval 1 (p ω))^2 ∂ν.toMeasure := by
  have hm (t : unitInterval) := (continuous_particleEval (X := X) t).measurable
  constructor
  · intro t
    rw [← lift.1 t, ← law]
    exact Subtype.ext (Measure.map_map (hm t) hp).symm
  · rw [particle_cost_eq ρ (hm 0) (hm 1) lift.2, ← law, ProbabilityMeasure.toMeasure_map]
    exact integral_map hp.aemeasurable (((hm 0).dist (hm 1)).pow_const (2:ℕ)).aestronglyMeasurable

/-- A prescribed Wasserstein geodesic represented by a dynamically optimal law
has exact quadratic particle cost between every two evaluation times, also after
gluing it into a larger joint law. -/
theorem IsParticleLift.cost_between_times {Ω : Type*} [MeasurableSpace Ω]
    {ρ : ProbabilityMeasure (particleGeodesics X)} {ξ : ℝ → Wasserstein X 2}
    (lift : IsParticleLift ρ ξ) (geod : EVIPaper.Sec2.IsGeodesic ξ)
    (ν : ProbabilityMeasure Ω) {p : Ω → particleGeodesics X}
    (hp : Measurable p) (law : ν.map p = ρ) (s t : unitInterval) :
    dist (ξ s) (ξ t)^2 = ∫ ω, dist (particleEval s (p ω)) (particleEval t (p ω))^2 ∂ν.toMeasure := by
  rw [geod.dist_eq s s.property t t.property, mul_pow, (lift.marginals_and_speed ν hp law).2,
    ← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro ω
  dsimp only
  rw [show dist (particleEval s (p ω)) (particleEval t (p ω)) =
    dist s t * dist (particleEval 0 (p ω)) (particleEval 1 (p ω)) from (p ω).property s t,
    Subtype.dist_eq, Real.dist_eq, abs_sub_comm (s:ℝ) t, mul_pow]

end CurvatureSign
