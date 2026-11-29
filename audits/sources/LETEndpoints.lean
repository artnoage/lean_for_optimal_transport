/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.Mass
import EVIPaper.Found.M.FinitePlans
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-! Author: codex. On ordinary finite measures the marginal terms of logarithmic
entropy–transport in LaM19 (3.3) are Mathlib's unnormalised KL divergences. We check its
extended range and the zero-factor cases of the optimizer statement in Theorem 3.3. -/

namespace Codex.LETReview

open EVIPaper MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- LaM19's marginal entropy on finite measures, including an infinite entropy integral. -/
theorem entropy_formula (η μ : FiniteMeasure X) (h : (η : Measure X) ≪ (μ : Measure X)) :
    klDiv (η : Measure X) (μ : Measure X) = ∫⁻ x,
      let t := ((η : Measure X).rnDeriv μ x).toReal
      ENNReal.ofReal (t * Real.log t - t + 1) ∂(μ : Measure X) := by
  have hF (t : ℝ) : klFun t = t * Real.log t - t + 1 := by rw [klFun_apply]; ring
  simpa only [hF] using klDiv_eq_lintegral_klFun_of_ac h

def Feasible (μ ν : FiniteMeasure X) (γ : FiniteMeasure (X × X)) : Prop :=
  (FinitePlan.first γ : Measure X) ≪ (μ : Measure X) ∧
    (FinitePlan.second γ : Measure X) ≪ (ν : Measure X)

/-- Logarithmic entropy–transport with a specified extended nonnegative transport cost. -/
noncomputable def objective (c : X × X → ℝ≥0∞) (μ ν : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) : ℝ≥0∞ :=
  klDiv (FinitePlan.first γ : Measure X) μ + klDiv (FinitePlan.second γ : Measure X) ν +
    ∫⁻ z, c z ∂(γ : Measure (X × X))

private theorem first_zero : FinitePlan.first (0 : FiniteMeasure (X × X)) = 0 :=
  (FinitePlan.first_zero_iff _).2 rfl

private theorem second_zero : FinitePlan.second (0 : FiniteMeasure (X × X)) = 0 :=
  (FinitePlan.second_zero_iff _).2 rfl

theorem zero_plan_cost (c : X × X → ℝ≥0∞) (μ ν : FiniteMeasure X) :
    objective c μ ν 0 = (μ : Measure X) univ + (ν : Measure X) univ := by
  simp [objective, first_zero, second_zero]

theorem infeasible_cost {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (c : X × X → ℝ≥0∞) (h : ¬ Feasible μ ν γ) : objective c μ ν γ = ⊤ := by
  by_cases h₀ : (FinitePlan.first γ : Measure X) ≪ (μ : Measure X)
  · have h₁ : ¬ (FinitePlan.second γ : Measure X) ≪ (ν : Measure X) := fun h₁ ↦ h ⟨h₀, h₁⟩
    simp [objective, klDiv_of_not_ac h₁]
  · simp [objective, klDiv_of_not_ac h₀]

/-- With either endpoint zero, absolute continuity of the corresponding marginal forces
the whole plan to vanish. This holds also when the base is empty or both endpoints vanish. -/
theorem feasible_zero_endpoint {μ ν : FiniteMeasure X} (h : μ = 0 ∨ ν = 0)
    (γ : FiniteMeasure (X × X)) : Feasible μ ν γ ↔ γ = 0 := by
  constructor
  · intro hγ
    rcases h with rfl | rfl
    · exact (FinitePlan.first_zero_iff _).mp
        (FiniteMeasure.toMeasure_injective (Measure.absolutelyContinuous_zero_iff.mp hγ.1))
    · exact (FinitePlan.second_zero_iff _).mp
        (FiniteMeasure.toMeasure_injective (Measure.absolutelyContinuous_zero_iff.mp hγ.2))
  · rintro rfl
    simp [Feasible, first_zero, second_zero]

private theorem zero_endpoint_minimizes (c : X × X → ℝ≥0∞) {μ ν : FiniteMeasure X}
    (h : μ = 0 ∨ ν = 0) (π : FiniteMeasure (X × X)) :
    objective c μ ν 0 ≤ objective c μ ν π := by
  by_cases hπ : Feasible μ ν π
  · rw [(feasible_zero_endpoint h π).mp hπ]
  · rw [infeasible_cost c hπ]
    exact le_top

/-- The zero plan is also the unique minimizer when optimization includes infeasible
plans with infinite objective. Its cost is finite because both endpoints are finite. -/
theorem zero_endpoint_unique_optimizer (c : X × X → ℝ≥0∞) {μ ν : FiniteMeasure X}
    (h : μ = 0 ∨ ν = 0) (γ : FiniteMeasure (X × X)) :
    (∀ π, objective c μ ν γ ≤ objective c μ ν π) ↔ γ = 0 := by
  constructor
  · intro hmin
    by_contra hγ
    have hbad : ¬ Feasible μ ν γ := fun hfeas ↦ hγ ((feasible_zero_endpoint h γ).mp hfeas)
    have hz := hmin 0
    rw [infeasible_cost c hbad, zero_plan_cost, top_le_iff] at hz
    exact (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) hz
  · rintro rfl
    exact zero_endpoint_minimizes c h

/-- The minimum of the ordinary base-plan objective agrees with the project's cone-plan
infimum at a zero endpoint. The identity uses no general LET–HK correspondence. -/
theorem zero_endpoint_minimum_eq_hkCostInf [Dist X] (c : X × X → ℝ≥0∞)
    (μ ν : FiniteMeasure X) (h : μ = 0 ∨ ν = 0) :
    IsLeast (range (objective c μ ν)) (hkCostInf ⟨μ⟩ ⟨ν⟩) := by
  have heq : objective c μ ν 0 = hkCostInf ⟨μ⟩ ⟨ν⟩ := by
    rw [zero_plan_cost]
    rcases h with rfl | rfl
    · simp [hkCostInf_zero_left]
    · simp [hkCostInf_zero_right]
  refine ⟨⟨0, heq⟩, ?_⟩
  rintro _ ⟨π, rfl⟩
  rw [← heq]
  exact zero_endpoint_minimizes c h π

/-- The product-scaled plan is the unique feasible plan and attains the stated minimum
over all finite plans if either scale factor vanishes. -/
theorem scaling_at_zero (c : X × X → ℝ≥0∞) (μ ν : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) (r s : ℝ≥0) (h : r = 0 ∨ s = 0) :
    let μ' := r ^ 2 • μ
    let ν' := s ^ 2 • ν
    let γ' := (r * s) • γ
    (∀ π, Feasible μ' ν' π ↔ π = γ') ∧
      objective c μ' ν' γ' = (r : ℝ≥0∞) ^ 2 * (μ : Measure X) univ +
        (s : ℝ≥0∞) ^ 2 * (ν : Measure X) univ ∧
      ∀ π, objective c μ' ν' γ' ≤ objective c μ' ν' π := by
  dsimp only
  have hγ : (r * s) • γ = 0 := by rcases h with rfl | rfl <;> simp
  have hμν : r ^ 2 • μ = 0 ∨ s ^ 2 • ν = 0 := by
    rcases h with rfl | rfl <;> simp
  rw [hγ]
  refine ⟨feasible_zero_endpoint hμν, ?_, zero_endpoint_minimizes c hμν⟩
  rw [zero_plan_cost]
  simp [Measure.smul_apply]

/-- LaM19's logarithmic transport cost at unit length scale. -/
noncomputable def cutoffCost {Y : Type*} [Dist Y] (z : Y × Y) : ℝ≥0∞ :=
  if dist z.1 z.2 < Real.pi / 2
  then ENNReal.ofReal (-2 * Real.log (Real.cos (dist z.1 z.2))) else ⊤

/-- The Dirac plan has the exact prescribed marginals at or beyond the cutoff. Its objective is
infinite, while the zero competitor for these same endpoints costs two. -/
theorem cutoff_atoms [Dist X] [MeasurableSingletonClass X] (x y : X)
    (hxy : Real.pi / 2 ≤ dist x y) :
    let μ := FiniteMeasureOps.pointMass x
    let ν := FiniteMeasureOps.pointMass y
    let γ := FiniteMeasureOps.pointMass (x, y)
    Feasible μ ν γ ∧ objective cutoffCost μ ν γ = ⊤ ∧ objective cutoffCost μ ν 0 = 2 := by
  dsimp only
  let γ := FiniteMeasureOps.pointMass (x, y)
  have h₀ : (FinitePlan.first γ : Measure X) = Measure.dirac x :=
    Measure.map_dirac' measurable_fst (x, y)
  have h₁ : (FinitePlan.second γ : Measure X) = Measure.dirac y :=
    Measure.map_dirac' measurable_snd (x, y)
  have hc : cutoffCost (x, y) = ⊤ := ite_eq_right hxy.not_gt
  change Feasible _ _ γ ∧ objective cutoffCost _ _ γ = ⊤ ∧ _
  refine ⟨?_, ?_, ?_⟩
  · unfold Feasible
    rw [h₀, h₁]
    exact ⟨Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
  · rw [objective, h₀, h₁]
    change klDiv (Measure.dirac x) (Measure.dirac x) +
      klDiv (Measure.dirac y) (Measure.dirac y) +
      (∫⁻ z, cutoffCost z ∂Measure.dirac (x, y)) = ⊤
    simp [hc]
  · rw [zero_plan_cost]
    norm_num [FiniteMeasureOps.pointMass]

/-- A single compact convex interval realizes both values at precisely the threshold,
under the domain assumptions of LaM22 as well as LaM19. -/
theorem cutoff_example :
    let x : Icc (0 : ℝ) (Real.pi / 2) := ⟨0, le_rfl, by positivity⟩
    let y : Icc (0 : ℝ) (Real.pi / 2) := ⟨Real.pi / 2, by positivity, le_rfl⟩
    let μ := FiniteMeasureOps.pointMass x
    let ν := FiniteMeasureOps.pointMass y
    let γ := FiniteMeasureOps.pointMass (x, y)
    Feasible μ ν γ ∧ objective cutoffCost μ ν γ = ⊤ ∧ objective cutoffCost μ ν 0 = 2 := by
  apply cutoff_atoms
  change Real.pi / 2 ≤ dist (0 : ℝ) (Real.pi / 2)
  simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]

#print axioms entropy_formula
#print axioms zero_plan_cost
#print axioms infeasible_cost
#print axioms feasible_zero_endpoint
#print axioms zero_endpoint_unique_optimizer
#print axioms zero_endpoint_minimum_eq_hkCostInf
#print axioms scaling_at_zero
#print axioms cutoff_atoms
#print axioms cutoff_example

end Codex.LETReview
