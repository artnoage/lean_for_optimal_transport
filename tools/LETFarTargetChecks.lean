/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETFarTarget
import EVIPaper.Found.E.LETRadial

/-! codex. Tests for exact deletion in ordinary LET, including the cutoff angle. -/

namespace LETFarTargetChecks

open EVIPaper EVIPaper.FiniteMeasureOps EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal NNReal

private theorem objective_pointPair (x y : ℝ) :
    objective (pointMass x) (pointMass y) (pointMass (x, y)) = cost (x, y) := by
  have hf : (Measure.dirac (x, y)).fst = Measure.dirac x := Measure.map_dirac' measurable_fst _
  have hs : (Measure.dirac (x, y)).snd = Measure.dirac y := Measure.map_dirac' measurable_snd _
  simp [objective, pointMass, hf, hs]

/-- A unit atom is transported on the diagonal and another unit atom is created at
exactly π/2. These endpoints have overlapping support and are not proportional. -/
theorem retained_and_cutoff_atom :
    let μ := pointMass (0 : ℝ)
    let ν := μ + pointMass (Real.pi / 2)
    let γ := μ.map (fun x ↦ (x, x))
    objective μ ν γ = 1 ∧
      objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2) ∧
      ∀ η, (∀ π, objective μ ν η ≤ objective μ ν π) ↔ η = γ := by
  intro μ ν γ
  let F : Set ℝ := {Real.pi / 2}
  have hF : MeasurableSet F := measurableSet_singleton _
  have hS : MeasurableSet ({0} : Set ℝ) := measurableSet_singleton _
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ F, Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = Real.pi / 2)
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  have hμ : (μ : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 := by simp [μ, pointMass]
  have ha : (0 : ℝ) ≠ Real.pi / 2 := ne_of_lt (by positivity)
  have hkeep : ν.restrict Fᶜ = μ := by
    apply FiniteMeasure.toMeasure_injective
    change (Measure.dirac 0 + Measure.dirac (Real.pi / 2)).restrict Fᶜ = Measure.dirac 0
    simp [F, Measure.restrict_add, restrict_dirac, ha]
  have hmass : (ν : Measure ℝ) F = 1 := by
    change (Measure.dirac 0 + Measure.dirac (Real.pi / 2) : Measure ℝ) F = 1
    simp [F, ha]
  refine ⟨?_, ?_, ?_⟩
  · rw [objective_farTarget hF hsep hμ ν, hkeep, objective_diagonal, hmass, zero_add]
  · apply (objective_eq_hkDistance_sq_farTarget_iff hS hF hsep ⟨μ⟩ ⟨ν⟩ hμ γ).mpr
    change objective μ (ν.restrict Fᶜ) γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν.restrict Fᶜ⟩ ^ 2)
    rw [hkeep, objective_diagonal, hkDistance_self]
    norm_num
  · intro η
    rw [minimizes_farTarget_iff hF hsep hμ ν, hkeep]
    simpa [γ] using minimizes_iff_eq_scaled_diagonal μ 1 1 η

/-- Arbitrary finite measures on the two closed half-lines have the unique zero
optimizer. The minimum is the sum of their masses, including when a mass vanishes. -/
theorem separated_half_lines (μ ν : HKMeasure ℝ)
    (hμ : (μ.toFiniteMeasure : Measure ℝ) (Iic 0)ᶜ = 0)
    (hν : (ν.toFiniteMeasure : Measure ℝ) (Ici (Real.pi / 2))ᶜ = 0) :
    IsLeast (range (objective μ.toFiniteMeasure ν.toFiniteMeasure))
        (ENNReal.ofReal (((μ.toFiniteMeasure : Measure ℝ) univ).toReal +
          ((ν.toFiniteMeasure : Measure ℝ) univ).toReal)) ∧
      ∀ γ, (∀ π, objective μ.toFiniteMeasure ν.toFiniteMeasure γ ≤
        objective μ.toFiniteMeasure ν.toFiniteMeasure π) ↔ γ = 0 := by
  have hsep : ∀ x ∈ Iic (0 : ℝ), ∀ y ∈ Ici (Real.pi / 2), Real.pi / 2 ≤ dist x y := by
    intro x hx y hy
    change x ≤ 0 at hx
    change Real.pi / 2 ≤ y at hy
    rw [Real.dist_eq, abs_of_nonpos (by linarith [Real.pi_pos] : x - y ≤ 0)]
    linarith
  refine ⟨?_, minimizes_iff_eq_zero_of_separated measurableSet_Ici hsep _ _ hμ hν⟩
  simpa only [hkDistance_sq_of_separated measurableSet_Iic measurableSet_Ici hsep μ ν hμ hν]
    using isLeast_hkDistance_sq_of_separated measurableSet_Iic measurableSet_Ici hsep μ ν hμ hν

/-- Below the cutoff a positive plan can cost strictly less than the zero plan. -/
theorem below_cutoff :
    objective (pointMass (0 : ℝ)) (pointMass (Real.pi / 3)) (pointMass (0, Real.pi / 3)) <
      objective (pointMass (0 : ℝ)) (pointMass (Real.pi / 3)) 0 := by
  rw [objective_pointPair, objective_zero]
  have hd : dist (0 : ℝ) (Real.pi / 3) = Real.pi / 3 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 3)]
  have hshort : Real.pi / 3 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hm : ((pointMass (0 : ℝ) : Measure ℝ) univ + (pointMass (Real.pi / 3) : Measure ℝ) univ) =
      ENNReal.ofReal 2 := by norm_num [pointMass]
  rw [cost, hd, ite_eq_left hshort, Real.cos_pi_div_three, hm,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  rw [one_div, Real.log_inv]
  linarith [Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)]

/-- Keeping the source on the deleted site would break the objective identity. -/
theorem source_on_deleted_site :
    let μ := pointMass (0 : ℝ)
    let γ := pointMass ((0 : ℝ), (0 : ℝ))
    objective μ μ γ = 0 ∧ objective μ (μ.restrict ({0} : Set ℝ)ᶜ) γ = ⊤ := by
  intro μ γ
  constructor
  · rw [objective_pointPair]
    simp [cost, Real.pi_pos]
  · have hz : μ.restrict ({0} : Set ℝ)ᶜ = 0 := by
      apply FiniteMeasure.toMeasure_injective
      change (Measure.dirac (0 : ℝ)).restrict ({0} : Set ℝ)ᶜ = 0
      simp [restrict_dirac]
    rw [hz]
    apply objective_eq_top_of_zero_endpoint (Or.inr rfl)
    intro h
    have hm := congrArg (fun η : FiniteMeasure (ℝ × ℝ) ↦ (η : Measure (ℝ × ℝ)) univ) h
    simp [γ, pointMass] at hm

/-- A plan with zero transport cost can still have infinite objective on both
sides of deletion because its second marginal is singular. -/
theorem singular_entropy_under_cut :
    let μ := pointMass (0 : ℝ)
    let ν := pointMass (2 : ℝ)
    let γ := pointMass ((0 : ℝ), (0 : ℝ))
    objective μ ν γ = ⊤ ∧ objective μ (ν.restrict ({2} : Set ℝ)ᶜ) γ = ⊤ := by
  intro μ ν γ
  have hF : MeasurableSet ({2} : Set ℝ) := measurableSet_singleton _
  have hsep : ∀ x ∈ ({0} : Set ℝ), ∀ y ∈ ({2} : Set ℝ), Real.pi / 2 ≤ dist x y := by
    rintro _ (rfl : _ = 0) _ (rfl : _ = 2)
    norm_num [Real.dist_eq]
    linarith [Real.pi_lt_four]
  have hμ : (μ : Measure ℝ) ({0} : Set ℝ)ᶜ = 0 := by simp [μ, pointMass]
  have hν : (ν : Measure ℝ) ({2} : Set ℝ)ᶜ = 0 := by simp [ν, pointMass]
  have hγ : γ ≠ 0 := by
    intro h
    have hm := congrArg (fun η : FiniteMeasure (ℝ × ℝ) ↦ (η : Measure (ℝ × ℝ)) univ) h
    simp [γ, pointMass] at hm
  have hz : ν.restrict ({2} : Set ℝ)ᶜ = 0 :=
    FiniteMeasure.toMeasure_injective (Measure.restrict_eq_zero.mpr hν)
  refine ⟨objective_eq_top_of_separated hF hsep μ ν hμ hν hγ, ?_⟩
  rw [hz, objective_eq_top_of_zero_endpoint (Or.inr rfl) hγ]

#print axioms retained_and_cutoff_atom
#print axioms separated_half_lines
#print axioms below_cutoff
#print axioms source_on_deleted_site
#print axioms singular_entropy_under_cut

end LETFarTargetChecks
