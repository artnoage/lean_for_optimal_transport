module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch6.HilbertMaps

/-!
# AGS Remark 6.2.11: essential injectivity of the transport map

If both `μ` and `ν` are regular, the optimal map `r` from `μ` to `ν` (Theorem 6.2.4 in `ℝᵈ`,
Theorem 6.2.10 in Hilbert spaces) is `μ`-essentially injective. The reverse optimal map `s`
satisfies `s ∘ r = id` `μ`-a.e.: by uniqueness of optimal plans, the graph plan of `r` is the
transpose of the graph plan of `s`.

* `ae_comp_eq_of_optimalMaps`: the abstract argument, for any cost.
* `ae_injective_optimalMap_hilbert`: Hilbert spaces, `c = ‖x − y‖^p / p`.
* `ae_injective_optimalMap_of_strictConvex`: `ℝᵈ`, `c = h(x − y)` with `h` strictly convex.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

section Swap

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

theorem planCost_map_swap {c : X × Y → ℝ≥0∞} (hc : Measurable c) (γ : ProbabilityMeasure (X × Y)) :
    planCost (c ∘ Prod.swap) (γ.map Prod.swap) = planCost c γ := by
  unfold planCost
  rw [ProbabilityMeasure.toMeasure_map, lintegral_map (hc.comp measurable_swap) measurable_swap]
  rfl

theorem kantorovichCost_swap {c : X × Y → ℝ≥0∞} (hc : Measurable c) (μ : ProbabilityMeasure X)
    (ν : ProbabilityMeasure Y) : kantorovichCost (c ∘ Prod.swap) ν μ = kantorovichCost c μ ν := by
  refine le_antisymm (le_iInf₂ fun γ hγ ↦ ?_) (le_iInf₂ fun γ hγ ↦ ?_)
  · rw [← planCost_map_swap hc γ]
    exact kantorovichCost_le_planCost (swap_mem_transportPlans hγ)
  · have hc' : Measurable (c ∘ Prod.swap) := hc.comp measurable_swap
    have h := planCost_map_swap hc' γ
    have hcc : (c ∘ Prod.swap) ∘ Prod.swap = c := by funext z; simp
    rw [hcc] at h
    rw [← h]
    exact kantorovichCost_le_planCost (swap_mem_transportPlans hγ)

theorem map_swap_mem_optimalPlans {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {γ : ProbabilityMeasure (Y × X)}
    (hγ : γ ∈ optimalPlans (c ∘ Prod.swap) ν μ) :
    γ.map Prod.swap ∈ optimalPlans c μ ν := by
  refine ⟨swap_mem_transportPlans hγ.1, ?_⟩
  have hc' : Measurable (c ∘ Prod.swap) := hc.comp measurable_swap
  have h := planCost_map_swap hc' γ
  have hcc : (c ∘ Prod.swap) ∘ Prod.swap = c := by funext z; simp
  rw [hcc] at h
  rw [h, hγ.2, kantorovichCost_swap hc]

/-- **The abstract argument of Remark 6.2.11.** If every optimal plan from `μ` to `ν` is the
graph plan of `r`, and the graph plan of `s` is optimal from `ν` to `μ` for the transposed cost,
then `s ∘ r = id` `μ`-a.e. -/
theorem ae_comp_eq_of_optimalMaps [MeasurableEq X] {c : X × Y → ℝ≥0∞} (hc : Measurable c)
    {μ : ProbabilityMeasure X} {ν : ProbabilityMeasure Y} {r : X → Y} {s : Y → X}
    (hr : Measurable r) (hs : Measurable s)
    (huniq : ∀ γ ∈ optimalPlans c μ ν, γ = graphPlan μ r)
    (hsopt : graphPlan ν s ∈ optimalPlans (c ∘ Prod.swap) ν μ) :
    ∀ᵐ x ∂(μ : Measure X), s (r x) = x := by
  have heq := huniq _ (map_swap_mem_optimalPlans hc hsopt)
  have hgs : ∀ᵐ z ∂((graphPlan ν s : ProbabilityMeasure (Y × X)) : Measure (Y × X)),
      z.2 = s z.1 := by
    rw [graphPlan, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff (measurable_id'.prodMk hs).aemeasurable
      (measurableSet_eq_fun measurable_snd (hs.comp measurable_fst))).2
      (Eventually.of_forall fun _ ↦ rfl)
  have hswap : ∀ᵐ z ∂(((graphPlan ν s).map Prod.swap :
      ProbabilityMeasure (X × Y)) : Measure (X × Y)), z.1 = s z.2 := by
    rw [ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_swap.aemeasurable
      (measurableSet_eq_fun measurable_fst (hs.comp measurable_snd))).2 hgs
  rw [heq, graphPlan, ProbabilityMeasure.toMeasure_map] at hswap
  exact (ae_of_ae_map (measurable_id'.prodMk hr).aemeasurable hswap).mono fun x hx ↦ hx.symm

/-- `s ∘ r = id` on a conull set makes `r` injective there. -/
theorem exists_injOn_of_ae_comp_eq [MeasurableEq X] {μ : Measure X} {r : X → Y} {s : Y → X} (hr : Measurable r)
    (hs : Measurable s) (h : ∀ᵐ x ∂μ, s (r x) = x) :
    ∃ A : Set X, MeasurableSet A ∧ μ Aᶜ = 0 ∧ InjOn r A := by
  refine ⟨{x | s (r x) = x}, measurableSet_eq_fun (hs.comp hr) measurable_id, ae_iff.1 h, ?_⟩
  intro a ha b hb hab
  rw [← ha, ← hb]
  exact congrArg s hab

end Swap

section Hilbert

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- **Remark 6.2.11, Hilbert spaces.** For `c = ‖x − y‖^p / p` and regular `μ, ν ∈ P_p(X)`, the
optimal maps `r : μ → ν` and `s : ν → μ` satisfy `s ∘ r = id` `μ`-a.e.; in particular `r` is
injective on a Borel set of full `μ`-measure. -/
theorem ae_injective_optimalMap_hilbert {p q : ℝ} (hpq : p.HolderConjugate q)
    {μ ν : ProbabilityMeasure X} (hμreg : IsRegularMeasure (μ : Measure X))
    (hνreg : IsRegularMeasure (ν : Measure X))
    (hμp : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(μ : Measure X) ≠ ⊤)
    (hνp : ∫⁻ y, ENNReal.ofReal (‖y‖ ^ p) ∂(ν : Measure X) ≠ ⊤) :
    ∃ r s : X → X, Measurable r ∧ Measurable s ∧
      graphPlan μ r ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) μ ν ∧
      graphPlan ν s ∈ optimalPlans (fun z ↦ ENNReal.ofReal (pCost p z)) ν μ ∧
      (∀ᵐ x ∂(μ : Measure X), s (r x) = x) ∧
      ∃ A : Set X, MeasurableSet A ∧ (μ : Measure X) Aᶜ = 0 ∧ InjOn r A := by
  obtain ⟨r, hr, -, -, hropt, hruniq⟩ := existsUnique_optimalMap_hilbert hpq hμreg hμp hνp
  obtain ⟨s, hs, -, -, hsopt, -⟩ := existsUnique_optimalMap_hilbert hpq hνreg hνp hμp
  have hp0 : 0 < p := by linarith [hpq.lt]
  set c : X × X → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (pCost p z) with hc
  have hcm : Measurable c := (ENNReal.continuous_ofReal.comp (continuous_pCost hp0)).measurable
  have hsym : c ∘ Prod.swap = c := by
    funext z
    simp [hc, pCost, norm_sub_rev]
  have hsopt' : graphPlan ν s ∈ optimalPlans (c ∘ Prod.swap) ν μ := by rw [hsym]; exact hsopt
  have hcomp := ae_comp_eq_of_optimalMaps hcm hr hs hruniq hsopt'
  exact ⟨r, s, hr, hs, hropt, hsopt, hcomp, exists_injOn_of_ae_comp_eq hr hs hcomp⟩

end Hilbert

section Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Remark 6.2.11, `ℝᵈ`.** Under the hypotheses of Theorem 6.2.4 and regularity of `ν`, the
optimal maps `r : μ → ν` (cost `h(x − y)`) and `s : ν → μ` (cost `h(x − y)` transposed) satisfy
`s ∘ r = id` `μ`-a.e.; in particular `r` is injective on a Borel set of full `μ`-measure. -/
theorem ae_injective_optimalMap_of_strictConvex {h : E → ℝ} (hh : StrictConvexOn ℝ univ h)
    (hh0 : ∀ z, 0 ≤ h z) {μ ν : ProbabilityMeasure E} (hμreg : IsRegularMeasure (μ : Measure E))
    (hνreg : IsRegularMeasure (ν : Measure E))
    (h613 : 0 < (μ : Measure E) {x | ∫⁻ y, ENNReal.ofReal (h (x - y)) ∂(ν : Measure E) < ⊤})
    (h614 : 0 < (ν : Measure E) {y | ∫⁻ x, ENNReal.ofReal (h (x - y)) ∂(μ : Measure E) < ⊤})
    (hfin_cost : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ≠ ⊤) :
    ∃ r s : E → E, Measurable r ∧ Measurable s ∧
      graphPlan μ r ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.1 - p.2))) μ ν ∧
      graphPlan ν s ∈ optimalPlans (fun p : E × E ↦ ENNReal.ofReal (h (p.2 - p.1))) ν μ ∧
      (∀ᵐ x ∂(μ : Measure E), s (r x) = x) ∧
      ∃ A : Set E, MeasurableSet A ∧ (μ : Measure E) Aᶜ = 0 ∧ InjOn r A := by
  set c : E × E → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (h (p.1 - p.2)) with hc
  have hcont_h : Continuous h := ConvexOn.continuous_of_finiteDimensional hh.convexOn
  have hcm : Measurable c :=
    (ENNReal.continuous_ofReal.comp (hcont_h.comp (continuous_fst.sub continuous_snd))).measurable
  obtain ⟨r, hr, -, hropt, hruniq, -⟩ :=
    existsUnique_optimalPlan_and_map_of_strictConvex hh hh0 hμreg h613 h614 hfin_cost
  -- the reverse problem, with `h̃ z = h (-z)`
  set h' : E → ℝ := fun z ↦ h (-z) with hh'def
  have hh' : StrictConvexOn ℝ univ h' := by
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have := hh.2 (mem_univ (-x)) (mem_univ (-y)) (neg_injective.ne hxy) ha hb hab
    show h (-(a • x + b • y)) < a • h (-x) + b • h (-y)
    rwa [neg_add, ← smul_neg, ← smul_neg]
  have hh0' : ∀ z, 0 ≤ h' z := fun z ↦ hh0 _
  have hc' : (fun p : E × E ↦ ENNReal.ofReal (h' (p.1 - p.2))) = c ∘ Prod.swap := by
    funext p; simp [hh'def, hc, neg_sub]
  have h613' : 0 < (ν : Measure E)
      {x | ∫⁻ y, ENNReal.ofReal (h' (x - y)) ∂(μ : Measure E) < ⊤} := by
    simpa [hh'def, neg_sub] using h614
  have h614' : 0 < (μ : Measure E)
      {y | ∫⁻ x, ENNReal.ofReal (h' (x - y)) ∂(ν : Measure E) < ⊤} := by
    simpa [hh'def, neg_sub] using h613
  have hfin' : kantorovichCost (fun p : E × E ↦ ENNReal.ofReal (h' (p.1 - p.2))) ν μ ≠ ⊤ := by
    rw [hc', kantorovichCost_swap hcm]; exact hfin_cost
  obtain ⟨s, hs, -, hsopt, -, -⟩ :=
    existsUnique_optimalPlan_and_map_of_strictConvex hh' hh0' hνreg h613' h614' hfin'
  have hsopt' : graphPlan ν s ∈ optimalPlans (c ∘ Prod.swap) ν μ := by rw [← hc']; exact hsopt
  have hcomp := ae_comp_eq_of_optimalMaps hcm hr hs hruniq hsopt'
  refine ⟨r, s, hr, hs, hropt, ?_, hcomp, exists_injOn_of_ae_comp_eq hr hs hcomp⟩
  have hfun : (fun p : E × E ↦ ENNReal.ofReal (h (p.2 - p.1))) =
      fun p ↦ ENNReal.ofReal (h' (p.1 - p.2)) := by
    funext p; simp [hh'def, neg_sub]
  rw [hfun]
  exact hsopt

end Euclidean

end GradientFlows
