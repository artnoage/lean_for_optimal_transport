/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETValue
import EVIPaper.Found.E.LETRadial

/-! codex. Checks of the reverse comparison at a short angle, at the cutoff, with
unused endpoint mass, and on the empty base. -/

namespace LETValueChecks

open EVIPaper EVIPaper.LogEntropyTransport EVIPaper.FiniteMeasureOps EVIPaper.PhysicalCone
  MeasureTheory Set
open scoped ENNReal

/-- A marginal obtained by restriction has unit inverse weight almost everywhere
on the retained component. Its lift recovers exactly that component. -/
theorem active_of_restriction {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) :
    μ.restrict (activeSet (μ.restrict S) μ) = μ.restrict S ∧
      μ (activeSet (μ.restrict S) μ)ᶜ = μ Sᶜ := by
  classical
  have hd := Measure.rnDeriv_withDensity (f := S.indicator (1 : X → ℝ≥0∞)) μ
    (measurable_const.indicator hS)
  rw [withDensity_indicator_one hS] at hd
  have he : activeSet (μ.restrict S) μ =ᵐ[μ] S := by
    filter_upwards [hd] with x hx
    apply propext
    change ((μ.restrict S).rnDeriv μ x).toReal ≠ 0 ↔ x ∈ S
    by_cases hs : x ∈ S <;> simp [hx, hs]
  exact ⟨Measure.restrict_congr_set he, measure_congr he.compl⟩

/-- A plan using just the unit at 0 leaves the full endpoint unit at 2 for the apex. -/
theorem retained_and_residual :
    let μ : Measure ℝ := Measure.dirac 0 + Measure.dirac 2
    let m : Measure ℝ := Measure.dirac 0
    homogeneousMarginal (m.map (inverseLift m μ)) = m ∧ μ (activeSet m μ)ᶜ = 1 := by
  intro μ m
  let S : Set ℝ := {0}
  have hS : MeasurableSet S := measurableSet_singleton _
  have hm : μ.restrict S = m := by
    simp [μ, m, S]
  have hac : m ≪ μ := hm ▸ Measure.restrict_le_self.absolutelyContinuous
  have h := active_of_restriction μ hS
  rw [hm] at h
  rw [homogeneousMarginal_inverseLift hac, h.1, h.2]
  simp [μ, S]

/-- Moving one unit on the diagonal and creating a second unit at the right angle
gives total cost one for the constructed cone plan and for the ordinary plan. -/
theorem completed_plan_at_cutoff :
    let μ := pointMass (0 : ℝ)
    let ν := μ + pointMass (Real.pi / 2)
    let γ := μ.map (fun x ↦ (x, x))
    AdmissiblePlan ⟨μ⟩ ⟨ν⟩ (conePlanOfOrdinary μ ν γ) ∧
      conePlanCost (conePlanOfOrdinary μ ν γ) = 1 ∧ objective μ ν γ = 1 := by
  intro μ ν γ
  let F : Set ℝ := {Real.pi / 2}
  have hF : MeasurableSet F := measurableSet_singleton _
  have hS : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ F, Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = Real.pi / 2)
    simp [Real.dist_eq, abs_of_nonneg Real.pi_div_two_pos.le]
  have hμ : (μ : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 := by simp [μ, pointMass]
  have ha : (0 : ℝ) ≠ Real.pi / 2 := Real.pi_div_two_pos.ne
  have hkeep : ν.restrict Fᶜ = μ := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac 0 + Measure.dirac (Real.pi / 2)).restrict Fᶜ = Measure.dirac 0
    simp [F, Measure.restrict_add, restrict_dirac, ha]
  have hmass : (ν : Measure ℝ) F = 1 := by
    change (Measure.dirac 0 + Measure.dirac (Real.pi / 2) : Measure ℝ) F = 1
    simp [F, ha]
  have hj : objective μ ν γ = 1 := by
    rw [objective_farTarget hF hsep hμ ν, hkeep, objective_diagonal, hmass, zero_add]
  have hv := hkDistance_farTarget_sq hS hF hsep (⟨μ⟩ : HKMeasure ℝ) ⟨ν⟩ hμ
  have hv' : hkCostInf ⟨μ⟩ ⟨ν⟩ = 1 := by
    rw [← hkDistance_sq, hv]
    simp [hkeep, hmass, hkDistance_self]
  obtain ⟨h₀, h₁⟩ := marginals_ac_of_objective_ne_top (hj.trans_ne (by simp))
  have had := conePlanOfOrdinary_admissible μ ν γ h₀ h₁
  exact ⟨had, le_antisymm ((conePlanOfOrdinary_cost_le μ ν γ h₀ h₁).trans_eq hj)
    (hv'.symm.le.trans (hkCostInf_le_cost had)), hj⟩

/-- At π/3 two unit cone radii cost one. Sending a full ordinary unit costs strictly more. -/
theorem strict_short_angle :
    PhysicalCone.cost (unitLift (0 : ℝ)) (unitLift (Real.pi / 3)) = 1 ∧
      1 < LogEntropyTransport.cost ((0 : ℝ), Real.pi / 3) := by
  have hd : dist (0 : ℝ) (Real.pi / 3) = Real.pi / 3 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  constructor
  · change ENNReal.ofReal ((1 : ℝ)^2 + 1^2 - 2 * 1 * 1 * Real.cos (min _ Real.pi)) = 1
    rw [hd, min_eq_left (by linarith [Real.pi_pos] : Real.pi/3 ≤ Real.pi), Real.cos_pi_div_three]
    norm_num
  · have hlog := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (1 / 2 : ℝ)) (by norm_num)
    rw [LogEntropyTransport.cost, hd, ite_eq_left (by linarith [Real.pi_pos]),
      Real.cos_pi_div_three]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one]
    linarith

/-- At the right angle the same ordinary unit competitor pays infinity while
its pair of unit cone radii has finite cost two. -/
theorem right_angle :
    PhysicalCone.cost (unitLift (0 : ℝ)) (unitLift (Real.pi / 2)) = 2 ∧
      LogEntropyTransport.cost ((0 : ℝ), Real.pi / 2) = ⊤ := by
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  constructor
  · change ENNReal.ofReal ((1 : ℝ)^2 + 1^2 - 2 * 1 * 1 * Real.cos (min _ Real.pi)) = 2
    rw [hd, min_eq_left (by linarith [Real.pi_pos] : Real.pi/2 ≤ Real.pi), Real.cos_pi_div_two]
    norm_num
  · simp [LogEntropyTransport.cost, hd]

/-- The value identity on the ordinary admissible class also covers an empty base. -/
theorem empty_base :
    (⨅ γ : OrdinaryPlan (0 : FiniteMeasure Empty) 0, objective 0 0 γ.1) = 0 := by
  simp [iInf_objective_ac_eq_hkDistance_sq, hkDistance_self]

#print axioms active_of_restriction
#print axioms retained_and_residual
#print axioms completed_plan_at_cutoff
#print axioms strict_short_angle
#print axioms right_angle
#print axioms empty_base

end LETValueChecks
