module

public import CurvatureSign.Transport.DiffuseTaylorParticles
public import CurvatureSign.Transport.BoundedParticleLaws

/-!
# Nonatomic split laws and their exact proximal time

One uniform coordinate selects an anchor on a radial segment. An independent
uniform coordinate sends a prescribed fraction of each particle's mass to one
of its two minimizers. The compact image of the first segment measures exactly
that fraction. All fractions have the same output mean and exact physical time.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory GradientFlows EVIPaper EVIPaper.Sec2 EVIPaper.PhysicalCone GraphCone
open scoped unitInterval

noncomputable def diffuseSquareLaw : ProbabilityMeasure (I × I) :=
  ⟨(volume : Measure I).prod volume,inferInstance⟩

variable (E : TaylorPotential)

private theorem radial_continuous {s : ℝ} {a : I → E.Cone}
    (h : ∀ u v, dist (a u) (a v) = dist (s*diffuseParameter E u) (s*diffuseParameter E v)) :
    Continuous a := by
  have H : Continuous (fun u : I ↦ s*diffuseParameter E u) := by unfold diffuseParameter; fun_prop
  rw [Metric.continuous_iff] at H ⊢
  simpa only [h] using H

private theorem radial_injective {s : ℝ} (hs : 0 < s) {a : I → E.Cone}
    (h : ∀ u v, dist (a u) (a v) = dist (s*diffuseParameter E u) (s*diffuseParameter E v)) :
    Function.Injective a := by
  intro u v eq
  have D := h u v
  rw [eq,dist_self] at D
  exact diffuseParameter_injective E (mul_left_cancel₀ hs.ne' (dist_eq_zero.mp D.symm))

noncomputable def diffuseSourceParticle (s : ℝ) (p : I × I) := diffuseParticleAnchor E s p.1

noncomputable def diffuseSelectedParticle (s : ℝ) (θ : I) (p : I × I) :=
  if p.2 ≤ θ then diffuseParticlePoint E true s p.1 else diffuseParticlePoint E false s p.1

theorem diffuseSourceParticle_measurable {s : ℝ} (hs : 0 < s) : Measurable (diffuseSourceParticle E s) :=
  ((radial_continuous E (diffuseAnchor_dist E hs.le)).comp continuous_fst).measurable

theorem diffuseSelectedParticle_measurable {s : ℝ} (hs : 0 < s) (θ : I) : Measurable (diffuseSelectedParticle E s θ) := by
  apply Measurable.ite (measurableSet_Iic.preimage measurable_snd)
  · exact ((radial_continuous E (diffuseParticle_dist E true hs.le)).comp continuous_fst).measurable
  · exact ((radial_continuous E (diffuseParticle_dist E false hs.le)).comp continuous_fst).measurable

theorem diffuseSourceParticle_bound {s : ℝ} (hs : 0 < s) (p : I × I) :
    dist (diffuseSourceParticle E s p) apex ≤ s/2 := (diffuseParticle_radius E hs true p.1).1

theorem diffuseSelectedParticle_bound {s : ℝ} (hs : 0 < s) (θ : I) (p : I × I) :
    dist (diffuseSelectedParticle E s θ p) apex ≤ 3*s/2 := by
  unfold diffuseSelectedParticle
  split <;> exact (diffuseParticle_radius E hs _ p.1).2

/-- Uniform distribution on the incoming radial segment. -/
noncomputable def diffuseInitialLaw {s : ℝ} (hs : 0 < s) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw (diffuseSourceParticle_measurable E hs) apex (diffuseSourceParticle_bound E hs)

/-- Each anchor sends a fraction θ into the first face and the rest into the second. -/
noncomputable def diffuseSplitLaw {s : ℝ} (hs : 0 < s) (θ : I) : Wasserstein E.Cone 2 :=
  boundedParticleLaw diffuseSquareLaw (diffuseSelectedParticle_measurable E hs θ) apex (diffuseSelectedParticle_bound E hs θ)

theorem diffuseLaws_dist_dirac {s : ℝ} (hs : 0 < s) (θ : I) :
    dist (diffuseInitialLaw E hs) (Wasserstein.dirac 2 apex) ≤ s/2 ∧
    dist (diffuseSplitLaw E hs θ) (Wasserstein.dirac 2 apex) ≤ 3*s/2 :=
  ⟨boundedParticleLaw_dist_dirac _ _ _ (diffuseSourceParticle_bound E hs),
    boundedParticleLaw_dist_dirac _ _ _ (diffuseSelectedParticle_bound E hs θ)⟩

private theorem two_images_null_singletons {Y : Type*} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {a b : I → Y} (ha : Function.Injective a) (hb : Function.Injective b)
    {f : I × I → Y} (hf : Measurable f) (choices : ∀ p, f p = a p.1 ∨ f p = b p.1) :
    NullSingletonClass (diffuseSquareLaw.map f).toMeasure := by
  constructor
  intro y
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply hf (measurableSet_singleton y)]
  have null {g : I → Y} (hg : Function.Injective g) : volume (g ⁻¹' {y}) = 0 :=
    (show (g ⁻¹' {y}).Subsingleton from fun _ hx _ hy ↦ hg (hx.trans hy.symm)).measure_zero _
  apply measure_mono_null (t := ((a ⁻¹' {y}) ∪ (b ⁻¹' {y})) ×ˢ univ)
  · intro p hp
    refine ⟨?_,mem_univ _⟩
    change f p = y at hp
    rcases choices p with H | H
    · exact Or.inl (H.symm.trans hp)
    · exact Or.inr (H.symm.trans hp)
  · change (volume : Measure I).prod volume _ = 0
    rw [Measure.prod_prod,measure_union_null (null ha) (null hb),zero_mul]

theorem diffuseLaws_null_singletons {s : ℝ} (hs : 0 < s) (θ : I) :
    NullSingletonClass (diffuseInitialLaw E hs).toProbabilityMeasure.toMeasure ∧
    NullSingletonClass (diffuseSplitLaw E hs θ).toProbabilityMeasure.toMeasure := by
  have inj := radial_injective E hs (diffuseAnchor_dist E hs.le)
  refine ⟨two_images_null_singletons inj inj (diffuseSourceParticle_measurable E hs) (fun _ ↦ Or.inl rfl),
    two_images_null_singletons (radial_injective E hs (diffuseParticle_dist E true hs.le))
      (radial_injective E hs (diffuseParticle_dist E false hs.le)) (diffuseSelectedParticle_measurable E hs θ) ?_⟩
  intro p
  unfold diffuseSelectedParticle
  split <;> simp

/-- The probability of the compact first-branch image recovers the splitting fraction. -/
theorem diffuseSplitLaw_first_mass {s : ℝ} (hs : 0 < s) (θ : I) :
    (diffuseSplitLaw E hs θ).toProbabilityMeasure.toMeasure (range (diffuseParticlePoint E true s)) =
      ENNReal.ofReal θ := by
  let q := diffuseParticlePoint E true s
  have compact : IsCompact (range q) := isCompact_range (radial_continuous E (diffuseParticle_dist E true hs.le))
  change (diffuseSquareLaw.toMeasure.map (diffuseSelectedParticle E s θ)) (range q) = _
  rw [Measure.map_apply (diffuseSelectedParticle_measurable E hs θ) compact.isClosed.measurableSet]
  have pre : (diffuseSelectedParticle E s θ) ⁻¹' range q = univ ×ˢ Iic θ := by
    ext p
    change (∃ u, q u = diffuseSelectedParticle E s θ p) ↔ _ ∧ p.2 ≤ θ
    by_cases H : p.2 ≤ θ
    · exact ⟨fun _ ↦ ⟨mem_univ _,H⟩,fun _ ↦ ⟨p.1,by simp [diffuseSelectedParticle,H,q]⟩⟩
    · refine ⟨fun ⟨u,h⟩ ↦ False.elim ?_,fun h ↦ False.elim (H h.2)⟩
      exact diffuseParticle_separate E hs u p.1 (by simpa only [diffuseSelectedParticle,ite_eq_right H,q] using h)
  rw [pre]
  change (volume : Measure I).prod volume (univ ×ˢ Iic θ) = _
  simp [Measure.prod_prod]

theorem diffuseSplitLaw_injective {s : ℝ} (hs : 0 < s) : Function.Injective (diffuseSplitLaw E hs) := by
  intro θ η eq
  have H := congrArg (fun μ : Wasserstein E.Cone 2 ↦ μ.toProbabilityMeasure.toMeasure
    (range (diffuseParticlePoint E true s))) eq
  change (diffuseSplitLaw E hs θ).toProbabilityMeasure.toMeasure _ =
    (diffuseSplitLaw E hs η).toProbabilityMeasure.toMeasure _ at H
  rw [diffuseSplitLaw_first_mass E hs,diffuseSplitLaw_first_mass E hs] at H
  exact Subtype.ext ((ENNReal.ofReal_eq_ofReal_iff θ.2.1 η.2.1).mp H)

/-- The common coefficient of the output mean at any particle time. -/
noncomputable def diffuseMeanCoefficient : ℝ :=
  ∫ p : I × I, diffuseParticleCoefficient E p.1 ∂diffuseSquareLaw.toMeasure

theorem diffuseSplitLaw_mean {s : ℝ} (hs : 0 < s) (θ : I) :
    meanPotential E.energy (diffuseSplitLaw E hs θ) = s*diffuseMeanCoefficient E := by
  obtain ⟨K,hK⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨_,H⟩ := mapped_meanPotential hK diffuseSquareLaw (diffuseSelectedParticle_measurable E hs θ) (μ := diffuseSplitLaw E hs θ) rfl
  rw [← H,diffuseMeanCoefficient,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro p
  change E.energy (diffuseSelectedParticle E s θ p) = s*diffuseParticleCoefficient E p.1
  unfold diffuseSelectedParticle
  split <;> exact diffuseParticle_energy E _ hs p.1

theorem diffuseSplitLaw_exact {s : ℝ} (hs : 0 < s) (θ : I) :
    IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) (s / potentialRate (s*diffuseMeanCoefficient E))
      (diffuseInitialLaw E hs) (diffuseSplitLaw E hs θ) := by
  obtain ⟨K,hK⟩ := exists_taylorPotential_lipschitz E
  have steps (p : I × I) : IsMMStep (fun y ↦ (E.energy y : EReal)) s (diffuseSourceParticle E s p) (diffuseSelectedParticle E s θ p) := by
    unfold diffuseSourceParticle diffuseSelectedParticle
    split <;> exact diffuseParticle_exact E _ hs p.1
  obtain ⟨plan,carried⟩ := mapped_exact_particle_plan hK.continuous diffuseSquareLaw
    (diffuseSourceParticle_measurable E hs) (diffuseSelectedParticle_measurable E hs θ) (ae_of_all _ steps)
  have step := (diffuseTaylorEnergy_step E (A := diffuseInitialLaw E hs) (X := diffuseSplitLaw E hs θ) hs plan carried).2
  rwa [diffuseSplitLaw_mean] at step

/-- For every sufficiently small positive physical mesh, a single nonatomic
initial law in the apex ball has an injectively interval-indexed family of
nonatomic exact minimizers in the same ball. -/
theorem diffuseTaylor_continuum (ρ τ : ℝ) (hτ : 0 < τ) (small : τ < 4*ρ/9) :
    ∃ A : Wasserstein E.Cone 2, A ∈ Metric.ball (Wasserstein.dirac 2 apex) ρ ∧
      NullSingletonClass A.toProbabilityMeasure.toMeasure ∧
      ∃ X : I → Wasserstein E.Cone 2, Function.Injective X ∧ ∀ θ,
        X θ ∈ Metric.ball (Wasserstein.dirac 2 apex) ρ ∧ NullSingletonClass (X θ).toProbabilityMeasure.toMeasure ∧
        IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A (X θ) := by
  obtain ⟨s,hs,eq⟩ := exists_potential_step_time hτ (diffuseMeanCoefficient E)
  have pos : 0 < s := lt_trans (half_pos hτ) hs.1
  have B := diffuseLaws_dist_dirac E pos 0
  refine ⟨diffuseInitialLaw E pos,B.1.trans_lt (by linarith only [hs.2,hτ,small]),
    (diffuseLaws_null_singletons E pos 0).1,diffuseSplitLaw E pos,diffuseSplitLaw_injective E pos,fun θ ↦ ?_⟩
  exact ⟨(diffuseLaws_dist_dirac E pos θ).2.trans_lt (by linarith only [hs.2,small]),
    (diffuseLaws_null_singletons E pos θ).2,eq.symm ▸ diffuseSplitLaw_exact E pos θ⟩

/-- Two diffuse minimizers contradict joint comparison at every prescribed
modulus and mesh for which the objective modulus is positive. -/
theorem diffuseTaylor_not_jointComparison (ρ τ ν : ℝ) (J : Set ℝ)
    (hτ : 0 < τ) (small : τ < 4*ρ/9) (hJ : τ ∈ J) (positive : 0 < 1/τ+ν) :
    ∃ A x y : Wasserstein E.Cone 2,
      (∀ μ ∈ ({A,x,y} : Set _), μ ∈ Metric.ball (Wasserstein.dirac 2 apex) ρ ∧
        NullSingletonClass μ.toProbabilityMeasure.toMeasure) ∧ x ≠ y ∧
      IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A x ∧
      IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A y ∧
      ¬JointComparisonOn (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) ν J A x y := by
  obtain ⟨A,hA,nA,X,inj,H⟩ := diffuseTaylor_continuum E ρ τ hτ small
  have diff : X 0 ≠ X 1 := fun eq ↦ zero_ne_one (inj eq)
  have x := H 0
  have y := H 1
  refine ⟨A,X 0,X 1,?_,diff,x.2.2,y.2.2,not_jointComparisonOn_of_two_minimizers
    (fun _ ↦ EReal.coe_ne_bot _) (EReal.coe_lt_top _) (EReal.coe_lt_top _) hJ positive diff x.2.2 y.2.2⟩
  intro μ hμ
  rcases hμ with rfl | rfl | h
  · exact ⟨hA,nA⟩
  · exact ⟨x.1,x.2.1⟩
  · obtain rfl : μ = X 1 := h
    exact ⟨y.1,y.2.1⟩

end CurvatureSign.Transport
