module

public import CurvatureSign.Transport.CommonBaseCurve
public import CurvatureSign.Transport.CommonCost

/-!
# The anchor comparison for a common-base Wasserstein curve

Optimality is used only for the two marginals that include the anchor.
The CAT(0) deficit keeps the cost of the induced endpoint coupling,
including when that coupling itself fails to be optimal.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set MeasureTheory TopologicalSpace GradientFlows EVIPaper EVIPaper.Sec2

variable {Y : Type*} [MetricSpace Y] [GeodesicSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y]

namespace CommonBasePlan

variable {a μ₀ μ₁ : Wasserstein Y 2} (P : CommonBasePlan a μ₀ μ₁) (C : CAT0On (univ : Set Y))

/-- The anchor inequality with the full cost Q of the endpoint particles. -/
theorem anchor_sq_atTime (t : unitInterval) :
    dist a (P.atTime C t)^2 ≤ (1-(t:ℝ))*dist a μ₀^2+(t:ℝ)*dist a μ₁^2-
      (t:ℝ)*(1-(t:ℝ))*P.modelCost := by
  let z := @Prod.fst Y (Y × Y)
  let x := fun p : Y × Y × Y ↦ p.2.1
  let y := fun p : Y × Y × Y ↦ p.2.2
  have hz : Measurable z := measurable_fst
  have hx : Measurable x := measurable_fst.comp measurable_snd
  have hy : Measurable y := measurable_snd.comp measurable_snd
  have ht := measurable_particlePoint C t
  have Iz : HasFiniteMoment 2 ((P.law.map z : ProbabilityMeasure Y) : Measure Y) :=
    P.map_anchor.symm ▸ a.hasFiniteMoment
  have Ix : HasFiniteMoment 2 ((P.law.map x : ProbabilityMeasure Y) : Measure Y) :=
    P.map_left.symm ▸ μ₀.hasFiniteMoment
  have Iy : HasFiniteMoment 2 ((P.law.map y : ProbabilityMeasure Y) : Measure Y) :=
    P.map_right.symm ▸ μ₁.hasFiniteMoment
  have I₀ := integrable_mapped_distance P.law hz hx Iz Ix
  have I₁ := integrable_mapped_distance P.law hz hy Iz Iy
  have IQ := integrable_mapped_distance P.law hx hy Ix Iy
  have It := integrable_mapped_distance P.law hz ht Iz (P.moment_particlePoint C t)
  have L := wasserstein_sq_eq_particle_cost P.law hz hx P.left_optimal
  have R := wasserstein_sq_eq_particle_cost P.law hz hy P.right_optimal
  apply (wasserstein_sq_le_particle_cost P.law hz ht P.map_anchor (ν := P.atTime C t) rfl).trans
  rw [L,R,modelCost]
  have bound := integral_mono It (((I₀.const_mul (1-(t:ℝ))).add (I₁.const_mul (t:ℝ))).sub
    (IQ.const_mul ((t:ℝ)*(1-(t:ℝ))))) (fun p ↦ cat0_anchor_sq C (z p)
      (baseChord_between (x p) (y p)) t.2)
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,
    ← integral_add (I₀.const_mul _) (I₁.const_mul _)]
  exact bound.trans_eq (integral_sub ((I₀.const_mul (1-(t:ℝ))).add (I₁.const_mul (t:ℝ)))
    (IQ.const_mul ((t:ℝ)*(1-(t:ℝ)))))

end CommonBasePlan

/-- An energy estimate on a common-base curve with the same Q as the
anchor yields the all-base, all-step AGS comparison for that energy. -/
theorem hasConvexMMFunctionalAllBases_of_commonBase_energy (C : CAT0On (univ : Set Y))
    {φ : Wasserstein Y 2 → EReal} (hbot : NeverBot φ) {lam : ℝ}
    (hφ : ∀ a ∈ dom φ, ∀ μ₀ ∈ dom φ, ∀ μ₁ ∈ dom φ, ∃ P : CommonBasePlan a μ₀ μ₁,
      ∀ t : unitInterval, φ (P.atTime C t) ≤
        (((1-(t:ℝ))*(φ μ₀).toReal+(t:ℝ)*(φ μ₁).toReal-
          lam/2*(t:ℝ)*(1-(t:ℝ))*P.modelCost : ℝ) : EReal)) :
    HasConvexMMFunctionalAllBases φ lam := by
  intro a ha μ₀ h₀ μ₁ h₁
  obtain ⟨P,hP⟩ := hφ a ha μ₀ h₀ μ₁ h₁
  let γ := fun t : ℝ ↦ P.atTime C (projIcc 0 1 zero_le_one t)
  have e₀ : γ 0 = μ₀ := by
    simpa only [γ,show projIcc 0 1 zero_le_one (0:ℝ) = 0 from
      projIcc_of_mem zero_le_one zero_mem_unit] using P.atTime_zero C
  have e₁ : γ 1 = μ₁ := by
    simpa only [γ,show projIcc 0 1 zero_le_one (1:ℝ) = 1 from
      projIcc_of_mem zero_le_one one_mem_unit] using P.atTime_one C
  refine ⟨γ,e₀,e₁,fun τ hτ hp ↦ ?_⟩
  apply endpoint_mm_of_common_cost hbot a γ (e₀.symm ▸ h₀) (e₁.symm ▸ h₁)
    (Q := P.modelCost) (by rw [e₀,e₁]; exact P.endpoint_sq_le) _ _ hτ hp
  · intro t ht
    simpa only [e₀,e₁,γ,projIcc_of_mem zero_le_one ht] using hP ⟨t,ht⟩
  · intro t ht
    simpa only [e₀,e₁,γ,projIcc_of_mem zero_le_one ht] using P.anchor_sq_atTime C ⟨t,ht⟩

end CurvatureSign.Transport

