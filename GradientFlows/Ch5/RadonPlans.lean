module

public import GradientFlows.Ch5.Tightness
public import GradientFlows.Ch5.PlanTightness
public import GradientFlows.Ch5.Gluing
public import GradientFlows.Ch5.CountableGluing

/-!
# Plans on Radon spaces

Compactness of transport plans and the disintegration and gluing theorems under the
Radon-space hypotheses of Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition
(2008), Remark 5.2.3 and §5.3, pp. 120–124. Written by codex.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory ProbabilityTheory Set TopologicalSpace

/-- The nonempty compact set of multiple plans from Remark 5.2.3. -/
theorem multiplePlans_nonempty_isCompact_of_radon {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, MetricSpace (E i)] [∀ i, SeparableSpace (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, BorelSpace (E i)] (hE : ∀ i, RadonSpace (E i)) (μ : (i : ι) → ProbabilityMeasure (E i)) :
    (multiplePlans μ).Nonempty ∧ IsCompact (multiplePlans μ) :=
  ⟨multiplePlans_nonempty μ, isCompact_multiplePlans μ fun i ↦ (hE i).isTight _⟩

/-- Theorem 5.3.1 with the Radon hypothesis on the source, including a.e. uniqueness. -/
theorem RadonSpace.exists_unique_disintegration {X Y : Type*} [MetricSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [MeasurableEq Y] (hX : RadonSpace X)
    (μ : Measure X) [IsProbabilityMeasure μ] {π : X → Y} (hπ : Measurable π) :
    ∃ κ : Kernel Y X, IsMarkovKernel κ ∧ IsDisintegration μ π κ ∧
      ∀ η : Kernel Y X, IsMarkovKernel η → IsDisintegration μ π η → η =ᵐ[μ.map π] κ := by
  obtain ⟨κ, hκ, hdis⟩ := exists_disintegration μ (hX.isTight μ) hπ
  exact ⟨κ, hκ, hdis, fun η _ hη ↦ hη.ae_eq hπ hdis⟩

/-- Common-source gluing in Lemma 5.3.2 when the last factor is Radon. -/
theorem RadonSpace.exists_commonSourceGluing {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MetricSpace Z] [SeparableSpace Z] [MeasurableSpace Z] [BorelSpace Z] (hZ : RadonSpace Z)
    (α : ProbabilityMeasure (X × Y)) (β : ProbabilityMeasure (X × Z))
    (hm : α.toMeasure.fst = β.toMeasure.fst) :
    ∃ ρ : ProbabilityMeasure (X × Y × Z), IsCommonSourceGluing ρ.toMeasure α β :=
  exists_commonSourceGluing_of_tight α β hm (hZ.isTight _)

/-- Both countable gluing constructions of Lemma 5.3.4 on Radon spaces. -/
theorem exists_countable_gluings_of_radon {E : ℕ → Type*} [∀ i, MetricSpace (E i)]
    [∀ i, SeparableSpace (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    (hE : ∀ n, RadonSpace (E (n + 1))) (μ : (n : ℕ) → ProbabilityMeasure (E n))
    (α : (n : ℕ) → ProbabilityMeasure (E n × E (n + 1)))
    (β : (n : ℕ) → ProbabilityMeasure (E 0 × E (n + 1)))
    (hα : ∀ n, α n ∈ transportPlans (μ n) (μ (n + 1)))
    (hβ : ∀ n, β n ∈ transportPlans (μ 0) (μ (n + 1))) :
    ∃ ρ σ : ProbabilityMeasure ((n : ℕ) → E n), ρ ∈ multiplePlans μ ∧ σ ∈ multiplePlans μ ∧
      (∀ n, ρ.toMeasure.map (fun x ↦ (x n, x (n + 1))) = α n) ∧
      ∀ n, σ.toMeasure.map (fun x ↦ (x 0, x (n + 1))) = β n :=
  exists_countable_gluings_of_tight μ α β hα hβ fun n ↦ (hE n).isTight _

end GradientFlows
