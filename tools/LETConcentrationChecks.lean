/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.LETConcentration
import EVIPaper.Found.M.FinitePlans

/-! codex. Boundary cases for the base-space source selected in Lemma 2.22. -/

namespace LETConcentrationChecks

open EVIPaper EVIPaper.LogEntropyTransport MeasureTheory Set
open scoped ENNReal

theorem empty_target {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X)
    (γ : FiniteMeasure (X × X)) (h : (γ : Measure (X × X)).fst ≪ (μ : Measure X)) :
    selectedSource μ γ ∅ = 0 := by
  apply Measure.absolutelyContinuous_zero_iff.mp
  simpa [restrictedSource] using selectedSource_ac_restrictedSource μ γ ∅ h

/-- All original source mass, even at the target, stays unselected for a zero plan. -/
theorem zero_plan {X : Type*} [MeasurableSpace X] (μ : FiniteMeasure X) (F : Set X) :
    selectedSource μ 0 F = 0 := by
  apply Measure.absolutelyContinuous_zero_iff.mp
  simpa [restrictedSource] using selectedSource_ac_restrictedSource μ 0 F (by simp)

theorem empty_base : selectedSource (0 : FiniteMeasure Empty) 0 univ = 0 :=
  zero_plan _ _

/-- Transporting one unit exactly π/2 has infinite objective for any endpoints. -/
theorem right_angle (μ ν : FiniteMeasure ℝ) :
    objective μ ν (FiniteMeasureOps.pointMass ((0 : ℝ), Real.pi / 2)) = ⊤ := by
  have hd : dist (0 : ℝ) (Real.pi / 2) = Real.pi / 2 := by
    simp [Real.dist_eq, abs_of_nonneg (by positivity : 0 ≤ Real.pi / 2)]
  have hc : cost ((0 : ℝ), Real.pi / 2) = ⊤ := by simp [cost, hd]
  unfold objective
  change _ + (∫⁻ z, cost z ∂Measure.dirac ((0 : ℝ), Real.pi / 2)) = ⊤
  rw [lintegral_dirac, hc, add_top]

/-- At the same site, transporting a unit costs zero and assigns that entire
unit of source mass to the singleton target. -/
theorem diagonal_atom (x : ℝ) :
    let μ := FiniteMeasureOps.pointMass x
    let γ := FiniteMeasureOps.pointMass (x, x)
    objective μ μ γ = 0 ∧ selectedSource μ γ {x} = (μ : Measure ℝ) := by
  classical
  intro μ γ
  have h₀ : (γ : Measure (ℝ × ℝ)).fst = (μ : Measure ℝ) :=
    Measure.map_dirac' measurable_fst (x, x)
  have h₁ : (γ : Measure (ℝ × ℝ)).snd = (μ : Measure ℝ) :=
    Measure.map_dirac' measurable_snd (x, x)
  have hθ : restrictedSource γ {x} = (μ : Measure ℝ) := by
    change ((Measure.dirac (x, x)).restrict (Prod.snd ⁻¹' {x})).fst = _
    rw [restrict_dirac' (measurable_snd (measurableSet_singleton x)), ite_eq_left (by simp)]
    exact h₀
  constructor
  · rw [objective, h₀, h₁]
    change InformationTheory.klDiv (μ : Measure ℝ) μ + InformationTheory.klDiv (μ : Measure ℝ) μ +
      (∫⁻ z, cost z ∂Measure.dirac (x, x)) = 0
    simp [cost, Real.pi_pos]
  · calc
      _ = (μ : Measure ℝ).withDensity 1 := by
        apply withDensity_congr_ae
        filter_upwards [Measure.rnDeriv_self (μ : Measure ℝ)] with y hy
        simp [selectedDensity, h₀, hθ, hy]
      _ = _ := withDensity_one

#print axioms empty_target
#print axioms zero_plan
#print axioms empty_base
#print axioms right_angle
#print axioms diagonal_atom

end LETConcentrationChecks
