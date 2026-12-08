module

public import GradientFlows.Ch6.Kantorovich
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Uniqueness of a transport map that attains the strict row minima

Integrating the least cost available in each row gives the cost of the
graph plan. Equality forces any other optimal plan onto the same graph.

Author: codex
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Filter MeasureTheory GradientFlows
open scoped ENNReal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y}

/-- If a map pushes the source law onto the target and uniquely minimizes
the cost within each row on full-measure sets, its graph is the unique
optimal plan. Only the cost of that graph must be finite. -/
theorem unique_plan_of_strict_row_minima {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    {T : X → Y} (hT : Measurable T) (hν : μ.map T = ν)
    (hfinite : planCost c (graphPlan μ T) ≠ ⊤)
    {A : Set X} {B : Set Y} (hA : ∀ᵐ x ∂(μ : Measure X), x ∈ A)
    (hB : ∀ᵐ y ∂(ν : Measure Y), y ∈ B)
    (hstrict : ∀ x ∈ A, ∀ y ∈ B, y ≠ T x → c (x,T x) < c (x,y)) :
    graphPlan μ T ∈ optimalPlans c μ ν ∧
      ∀ ρ ∈ optimalPlans c μ ν, ρ = graphPlan μ T := by
  have hg : graphPlan μ T ∈ transportPlans μ ν := hν ▸ graphPlan_mem_transportPlans μ hT.aemeasurable
  let row := fun p : X × Y ↦ c (p.1,T p.1)
  have row_cost (ρ : ProbabilityMeasure (X × Y)) (hρ : ρ ∈ transportPlans μ ν) :
      ∫⁻ p, row p ∂(ρ : Measure (X × Y)) = planCost c (graphPlan μ T) := by
    rw [planCost_graphPlan c hc _ hT,← hρ.1]
    exact (lintegral_map (hc.comp (measurable_id.prodMk hT)) measurable_fst).symm
  have support (ρ : ProbabilityMeasure (X × Y)) (hρ : ρ ∈ transportPlans μ ν) :
      ∀ᵐ p ∂(ρ : Measure (X × Y)), p.1 ∈ A ∧ p.2 ∈ B := by
    have h₀ : ∀ᵐ p ∂(ρ : Measure (X × Y)), p.1 ∈ A := by
      apply ae_of_ae_map measurable_fst.aemeasurable
      change ∀ᵐ x ∂(ρ : Measure (X × Y)).fst, x ∈ A
      rwa [hρ.1]
    have h₁ : ∀ᵐ p ∂(ρ : Measure (X × Y)), p.2 ∈ B := by
      apply ae_of_ae_map measurable_snd.aemeasurable
      change ∀ᵐ y ∂(ρ : Measure (X × Y)).snd, y ∈ B
      rwa [hρ.2]
    exact h₀.and h₁
  have lower (ρ : ProbabilityMeasure (X × Y)) (hρ : ρ ∈ transportPlans μ ν) :
      row ≤ᵐ[(ρ : Measure (X × Y))] c := by
    filter_upwards [support ρ hρ] with p hp
    change c (p.1,T p.1) ≤ c (p.1,p.2)
    by_cases h : p.2 = T p.1
    · rw [h]
    · exact (hstrict p.1 hp.1 p.2 hp.2 h).le
  have opt : graphPlan μ T ∈ optimalPlans c μ ν := by
    refine ⟨hg,le_antisymm (le_iInf₂ fun ρ hρ ↦ ?_) (kantorovichCost_le_planCost hg)⟩
    rw [← row_cost ρ hρ]
    exact lintegral_mono_ae (lower ρ hρ)
  refine ⟨opt,?_⟩
  intro ρ hρ
  have costs : (∫⁻ p, c p ∂(ρ : Measure (X × Y))) = ∫⁻ p, row p ∂(ρ : Measure (X × Y)) :=
    hρ.2.trans (opt.2.symm.trans (row_cost ρ hρ.1).symm)
  have he := ae_eq_of_ae_le_of_lintegral_le (lower ρ hρ.1)
    (fun ht ↦ hfinite ((row_cost ρ hρ.1).symm.trans ht)) hc.aemeasurable costs.le
  have hgraph : ∀ᵐ p ∂(ρ : Measure (X × Y)), p.2 = T p.1 := by
    filter_upwards [support ρ hρ.1,he] with p hp eq
    by_contra hn
    exact (hstrict p.1 hp.1 p.2 hp.2 hn).ne eq
  have hfst : ρ.map Prod.fst = μ := Subtype.ext hρ.1.1
  simpa only [hfst] using eq_graphPlan_of_ae hT.aemeasurable hgraph

end CurvatureSign.Transport

