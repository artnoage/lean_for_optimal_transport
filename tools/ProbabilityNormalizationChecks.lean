/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.ProbabilityNormalization
import EVIPaper.Found.E.Mass

/-! codex. Boundary checks for probability normalization and the zero endpoint claims. -/
namespace ProbabilityNormalizationChecks

open MeasureTheory Set EVIPaper EVIPaper.PhysicalCone EVIPaper.ConePair EVIPaper.FiniteMeasureOps
open scoped ENNReal

/-- With one nonzero endpoint the zero cone plan is infeasible. -/
theorem zero_cone_plan_infeasible :
    ¬ AdmissiblePlan ⟨pointMass (0 : ℝ)⟩ ⟨0⟩ 0 := by
  intro h
  have hm := h.first_radial_moment
  simp [pointMass] at hm

/-- At two zero endpoints distinct finite cone plans attain the same infimum. -/
theorem distinct_zero_minimizers {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] :
    ∃ α β : FiniteMeasure (PhysicalCone X × PhysicalCone X), α ≠ β ∧
      AdmissiblePlan ⟨0⟩ ⟨0⟩ α ∧ AdmissiblePlan ⟨0⟩ ⟨0⟩ β ∧
      conePlanCost α = hkCostInf (⟨0⟩ : HKMeasure X) ⟨0⟩ ∧
      conePlanCost β = hkCostInf (⟨0⟩ : HKMeasure X) ⟨0⟩ := by
  let β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X) :=
    ⟨Measure.dirac (apex, apex), Measure.dirac.isProbabilityMeasure⟩
  have hβ : IsSphericalPlan ⟨0⟩ ⟨0⟩ β := SphericalNormalization.apex_isSphericalPlan
  have h0 : AdmissiblePlan (⟨0⟩ : HKMeasure X) ⟨0⟩ 0 := by
    constructor <;> simp [homogeneousMarginalAt]
  refine ⟨0, β.toFiniteMeasure, ?_, h0, hβ.1, ?_, ?_⟩
  · intro he
    simpa using congrArg FiniteMeasure.mass he
  · rw [h0.cost_zero_right, hkCostInf_zero_right]
  · rw [hβ.1.cost_zero_right, hkCostInf_zero_right]

/-- With a single unit endpoint normalization puts the occupied radius at one and the other
coordinate at the vertex. -/
theorem unit_to_zero :
    ∃ β : ProbabilityMeasure (PhysicalCone ℝ × PhysicalCone ℝ),
      IsSphericalPlan ⟨pointMass (0 : ℝ)⟩ ⟨0⟩ β ∧
      ∀ᵐ z ∂(β : Measure (PhysicalCone ℝ × PhysicalCone ℝ)), radius z.1 = 1 ∧ z.2 = apex := by
  obtain ⟨β, hβ, _⟩ := (apexSplitPlan_admissible ⟨pointMass (0 : ℝ)⟩ ⟨0⟩).exists_sphericalPlan
  refine ⟨β, hβ, ?_⟩
  have htail : ∀ᵐ z ∂(β : Measure (PhysicalCone ℝ × PhysicalCone ℝ)), z.2 = apex := by
    simpa [coord] using ae_coord_apex_of_homogeneous_zero 1 β.toFiniteMeasure hβ.1.2
  have hm : (pointMass (0 : ℝ)).mass = 1 := by
    apply ENNReal.coe_injective
    rw [FiniteMeasure.ennreal_mass]
    simp [pointMass]
  filter_upwards [hβ.2, htail] with z hz hv
  refine ⟨?_, hv⟩
  have hs : radius z.1 ^ 2 = 1 := by
    simpa only [radiusSqSum, hv, radius_apex, zero_pow (by decide : 2 ≠ 0), add_zero, hm,
      FiniteMeasure.zero_mass, NNReal.coe_one] using hz
  nlinarith [radius_nonneg z.1]

/-- For any empty base, all endpoint pairs admit exactly the spherical apex probability. -/
theorem empty_base {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsEmpty X] (μ ν : HKMeasure X) :
    ∃ β : ProbabilityMeasure (PhysicalCone X × PhysicalCone X),
      IsSphericalPlan μ ν β ∧
      (β : Measure (PhysicalCone X × PhysicalCone X)) = Measure.dirac (apex, apex) ∧
      conePlanCost β.toFiniteMeasure = hkCostInf μ ν := by
  have zero (η : FiniteMeasure X) : η = 0 :=
    FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)
  obtain ⟨μ⟩ := μ
  obtain ⟨ν⟩ := ν
  obtain rfl := zero μ
  obtain rfl := zero ν
  refine ⟨_, SphericalNormalization.apex_isSphericalPlan, rfl, ?_⟩
  rw [SphericalNormalization.apex_isSphericalPlan.1.cost_zero_right, hkCostInf_zero_right]

#print axioms zero_cone_plan_infeasible
#print axioms distinct_zero_minimizers
#print axioms unit_to_zero
#print axioms empty_base
end ProbabilityNormalizationChecks
