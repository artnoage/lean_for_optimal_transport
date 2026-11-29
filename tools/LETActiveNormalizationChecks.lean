/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETActiveNormalization

/-! codex. Normalized and unnormalized acute pairs, a nonoptimal ordinary competitor,
the residual legs at the exact cutoff, and the empty base. -/

namespace LETActiveNormalizationChecks

open MeasureTheory EVIPaper EVIPaper.LogEntropyTransport EVIPaper.PhysicalCone
  EVIPaper.FiniteMeasureOps Set
open scoped ENNReal NNReal

/-- At π/3 the radii (2,1) have unit match. The radii (1,1) give strict inequality. -/
theorem acute_weights :
    let p : ℝ × Ioi (0 : ℝ) := (0, ⟨2, by norm_num⟩)
    let u : ℝ × Ioi (0 : ℝ) := (0, ⟨1, by norm_num⟩)
    let q : ℝ × Ioi (0 : ℝ) := (Real.pi / 3, ⟨1, by norm_num⟩)
    PhysicalCone.cost (positive p) (positive q) =
        weightedEntropy (p.2.1 ^ 2) 1 + weightedEntropy (q.2.1 ^ 2) 1 + cost (p.1, q.1) ∧
      PhysicalCone.cost (positive u) (positive q) <
        weightedEntropy (u.2.1 ^ 2) 1 + weightedEntropy (q.2.1 ^ 2) 1 + cost (u.1, q.1) := by
  intro p u q
  have hd : dist (0 : ℝ) (Real.pi / 3) = Real.pi / 3 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  have hle : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  constructor
  · apply (positive_cost_eq_entropy_add_cost_iff p q).mpr
    norm_num [matchedWeight, p, q, hd, min_eq_left hle, Real.cos_pi_div_three]
  · apply lt_of_le_of_ne (positive_cost_le_entropy_add_cost u q)
    intro he
    have h := (positive_cost_eq_entropy_add_cost_iff u q).mp he
    norm_num [matchedWeight, u, q, hd, min_eq_left hle, Real.cos_pi_div_three] at h

/-- Sending a whole ordinary unit between two unit endpoints at π/3 is admissible.
The weighted projection after lifting instead sends half a unit. -/
theorem nonoptimal_acute_projection :
    let z : ℝ × ℝ := (0, Real.pi / 3)
    let π := pointMass z
    let μ := FinitePlan.first π
    let ν := FinitePlan.second π
    let γ : OrdinaryPlan μ ν := ⟨π, Measure.AbsolutelyContinuous.rfl, Measure.AbsolutelyContinuous.rfl⟩
    (planOfCone 0 (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2) : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (1 / 2 : ℝ) • Measure.dirac z := by
  intro z π μ ν γ
  rw [planOfCone_conePlanOfOrdinary_measure (μ := μ) (ν := ν) 0 γ]
  change (Measure.dirac z).withDensity _ = _
  rw [dirac_withDensity]
  have hfst : (π : Measure (ℝ × ℝ)).fst = Measure.dirac z.1 := Measure.map_dirac z
  have hsnd : (π : Measure (ℝ × ℝ)).snd = Measure.dirac z.2 := Measure.map_dirac z
  have hi (x : ℝ) : inverseWeight (Measure.dirac x) (Measure.dirac x) x = 1 := by
    have h : (Measure.dirac x).rnDeriv (Measure.dirac x) x = 1 :=
      by simpa [Filter.EventuallyEq, ae_dirac_eq] using Measure.rnDeriv_self (Measure.dirac x)
    simp [inverseWeight, h]
  have hmu : (μ : Measure ℝ) = Measure.dirac z.1 := hfst
  have hnu : (ν : Measure ℝ) = Measure.dirac z.2 := hsnd
  have hd : dist (0 : ℝ) (Real.pi / 3) = Real.pi / 3 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  change ENNReal.ofReal (matchedWeight (√(inverseWeight (π : Measure (ℝ × ℝ)).fst μ z.1))
    (√(inverseWeight (π : Measure (ℝ × ℝ)).snd ν z.2)) z) • Measure.dirac z = _
  rw [hfst, hsnd, hmu, hnu, hi, hi]
  norm_num [matchedWeight, z, hd, min_eq_left (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi / 2),
    Real.cos_pi_div_three]

/-- A Borel density may be zero at the unused source atom, where the canonical reciprocal
uses a positive fallback. Both choices lift the transported unit to the same cone measure. -/
theorem density_on_unused_atom :
    let μ := pointMass (0 : ℝ) + pointMass 2
    let ν := pointMass (0 : ℝ)
    let π := pointMass ((0, 0) : ℝ × ℝ)
    let a := ({0} : Set ℝ).indicator (1 : ℝ → ℝ≥0)
    π.map (fun z ↦ (scale (√(a z.1 : ℝ)) (unitLift z.1), unitLift z.2)) =
      π.map (inversePair μ ν π) := by
  intro μ ν π a
  have hf : (π : Measure (ℝ × ℝ)).fst = Measure.dirac (0 : ℝ) :=
    Measure.map_dirac ((0, 0) : ℝ × ℝ)
  have hs : (π : Measure (ℝ × ℝ)).snd = Measure.dirac (0 : ℝ) :=
    Measure.map_dirac ((0, 0) : ℝ × ℝ)
  have h₀ : (π : Measure (ℝ × ℝ)).fst ≪ (μ : Measure ℝ) := by
    rw [hf]
    exact (Measure.le_add_right (le_refl (Measure.dirac (0 : ℝ)))).absolutelyContinuous
  have h₁ : (π : Measure (ℝ × ℝ)).snd ≪ (ν : Measure ℝ) := hs ▸ Measure.AbsolutelyContinuous.rfl
  let γ : OrdinaryPlan μ ν := ⟨π, h₀, h₁⟩
  have hsing : Measure.dirac (2 : ℝ) ⟂ₘ (π : Measure (ℝ × ℝ)).fst := by
    rw [hf]
    exact ⟨{0}, measurableSet_singleton _, by simp, by simp⟩
  have hμ : (μ : Measure ℝ) = Measure.dirac 2 + (π : Measure (ℝ × ℝ)).fst.withDensity
      (fun x ↦ (a x : ℝ≥0∞)) := by
    rw [hf, dirac_withDensity]
    change Measure.dirac (0 : ℝ) + Measure.dirac 2 = Measure.dirac 2 + (a 0 : ℝ≥0∞) • Measure.dirac 0
    simp [a, add_comm]
  have hν : (ν : Measure ℝ) = 0 + (π : Measure (ℝ × ℝ)).snd.withDensity
      (fun x ↦ ((1 : ℝ → ℝ≥0) x : ℝ≥0∞)) := by
    rw [hs]
    simp [ν, pointMass]
  have he := activeLift_eq_of_decompositions (a := a) (b := fun _ ↦ (1 : ℝ≥0)) γ
    (measurable_const.indicator (measurableSet_singleton _)) measurable_const hsing
    Measure.MutuallySingular.zero_left hμ hν
  change π.map (fun z ↦ (scale (√(a z.1 : ℝ)) (unitLift z.1), scale (√(1 : ℝ)) (unitLift z.2))) =
    π.map (inversePair μ ν π) at he
  simpa only [Real.sqrt_one, scale_one] using he

/-- A full unit of source and a full unit of target at distance π/2 are unmatched.
The completed optimizer has two units on pairs of match zero, and its projection is zero. -/
theorem residual_legs_at_cutoff :
    let y := Real.pi / 2
    let μ := pointMass (0 : ℝ)
    let ν := pointMass y
    let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
    let α := conePlanOfOrdinary μ ν γ.1
    conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩ ∧
      planOfCone 0 (conePlanOfOrdinary_admissible μ ν γ.1 γ.2.1 γ.2.2) = 0 ∧
      relaxedConeCost μ ν 0 = 2 ∧ (α : Measure _) {p | coneMatch (0 : ℝ) p = 0} = 2 := by
  intro y μ ν γ α
  let F : Set ℝ := {y}
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ z ∈ F, Real.pi / 2 ≤ dist x z := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = y)
    simp [y, Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hmin : ∀ η : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν η.1 := fun η ↦
    (minimizes_iff_eq_zero_of_separated (measurableSet_singleton y) hsep μ ν (by simp [μ, pointMass])
      (by simp [ν, pointMass]) 0).mpr rfl η.1
  refine ⟨conePlanOfOrdinary_optimal_of_minimizes γ hmin,
    planOfCone_conePlanOfOrdinary_of_minimizes 0 γ hmin, ?_, ?_⟩
  · simp [relaxedConeCost, conePlanCost, homogeneousMarginalAt, μ, ν, pointMass, one_add_one_eq_two]
  have hm : MeasurableSet {p : PhysicalCone ℝ × PhysicalCone ℝ | coneMatch (0 : ℝ) p = 0} :=
    measurableSet_eq_fun (measurable_coneMatch 0) measurable_const
  have hinactive (x : ℝ) : (Measure.dirac x) (activeSet 0 (Measure.dirac x))ᶜ = 1 := by
    have hr : (0 : Measure ℝ).rnDeriv (Measure.dirac x) x = 0 := by
      simpa [Filter.EventuallyEq, ae_dirac_eq] using Measure.rnDeriv_zero (Measure.dirac x)
    simp [activeSet, hr]
  simp only [α, γ, conePlanOfOrdinary, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_map,
    FiniteMeasure.toMeasure_zero, Measure.map_zero, Measure.fst_zero, Measure.snd_zero, zero_add,
    apexSplitPlan, FiniteMeasure.restrict_measure_eq, Measure.add_apply,
    Measure.map_apply (measurable_unitLift.prodMk measurable_const) hm,
    Measure.map_apply (measurable_const.prodMk measurable_unitLift) hm]
  have hd : (fun x : ℝ ↦ (unitLift x, (apex : PhysicalCone ℝ))) ⁻¹' {p | coneMatch (0 : ℝ) p = 0} = univ := by
    ext x
    simp [coneMatch, matchedWeight, radius, apex]
  have hc : (fun x : ℝ ↦ ((apex : PhysicalCone ℝ), unitLift x)) ⁻¹' {p | coneMatch (0 : ℝ) p = 0} = univ := by
    ext x
    simp [coneMatch, matchedWeight, radius, apex]
  rw [hd, hc, Measure.restrict_apply_univ, Measure.restrict_apply_univ]
  change (Measure.dirac (0 : ℝ)) (activeSet 0 (Measure.dirac 0))ᶜ +
    (Measure.dirac y) (activeSet 0 (Measure.dirac y))ᶜ = 2
  rw [hinactive, hinactive]
  norm_num

/-- The normalization in ordinary coordinates needs no distinguished point on an empty base. -/
theorem empty_base {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsEmpty X] (μ ν : FiniteMeasure X) :
    let γ : OrdinaryPlan μ ν := ⟨0, by simp⟩
    ∀ᵐ z ∂(γ.1 : Measure (X × X)), let p := inversePair μ ν γ.1 z
      matchedWeight (radius p.1) (radius p.2) z = 1 := by
  intro γ
  apply ae_inversePair_matchedWeight_eq_one γ
  intro π
  change objective μ ν 0 ≤ _
  simp [objective_zero, Set.univ_eq_empty_iff.mpr ‹IsEmpty X›]

#print axioms acute_weights
#print axioms nonoptimal_acute_projection
#print axioms density_on_unused_atom
#print axioms residual_legs_at_cutoff
#print axioms empty_base

end LETActiveNormalizationChecks
