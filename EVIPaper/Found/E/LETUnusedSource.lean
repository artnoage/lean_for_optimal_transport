module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETFarTarget
public import EVIPaper.Found.E.LETValue
public import EVIPaper.Found.E.Scaling
public import EVIPaper.Found.M.FinitePlans
import Mathlib.Tactic

/-!
# Restoring mass from a source region unused by an optimal plan

A source region of zero first marginal pays its entire mass in entropy.
Restoring the radius of that mass by a factor `r` improves the squared HK
cost to first order in `r`, while adding only order `r²` mass.
Author: codex.
-/

@[expose] public section
noncomputable section
namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [SecondCountableTopology X]

/-- A measurable region unused by the first marginal contributes its full source
mass to the squared optimum. This includes source atoms on the boundary of the region. -/
theorem hkDistance_sq_split_unused_source {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (hopt : objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hunused : γ.toMeasure.fst A = 0) :
    hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 =
      hkDistance ⟨μ.restrict Aᶜ⟩ ⟨ν⟩ ^ 2 + ((μ.restrict A).mass : ℝ) := by
  have hsplit : μ.restrict Aᶜ + μ.restrict A = μ := by
    rw [add_comm, FiniteMeasureOps.restrict_add_compl _ hA]
  apply le_antisymm
  · have h := hkDistance_sq_add_le ⟨μ.restrict Aᶜ⟩ ⟨ν⟩ ⟨μ.restrict A⟩ ⟨0⟩
    simpa only [hsplit, add_zero, hkDistance_zero_right_sq,
      ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using h
  · have hpart := klDiv_eq_restrict_compl_add γ.toMeasure.fst μ.toMeasure hA hunused
    have heq : objective μ ν γ = objective (μ.restrict Aᶜ) ν γ + μ.toMeasure A := by
      simp only [objective, FiniteMeasure.restrict_measure_eq, hpart]
      ac_rfl
    have h := (add_le_add_left (hkDistance_sq_le_objective (μ.restrict Aᶜ) ν γ)
      (μ.toMeasure A)).trans_eq (heq.symm.trans hopt)
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _)] at hreal
    simpa only [ENNReal.toReal_ofReal (sq_nonneg _), FiniteMeasure.restrict_mass,
      ← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal] using hreal

/-- Exact radial gain bound when a portion of source mass has zero plan marginal.
The added endpoint mass is `r²` times the original restriction. -/
theorem hkDistance_sq_add_unused_source {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    (hopt : objective μ ν γ = ENNReal.ofReal (hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2))
    {A : Set X} (hA : MeasurableSet A) (hunused : γ.toMeasure.fst A = 0) (r : ℝ≥0) :
    hkDistance ⟨μ⟩ ⟨ν + r ^ 2 • μ.restrict A⟩ ^ 2 ≤
      hkDistance ⟨μ⟩ ⟨ν⟩ ^ 2 + ((r : ℝ) ^ 2 - 2 * r) * (μ.restrict A).mass := by
  have hsplit : μ.restrict Aᶜ + μ.restrict A = μ := by
    rw [add_comm, FiniteMeasureOps.restrict_add_compl _ hA]
  have hc := hkDistance_sq_add_le ⟨μ.restrict Aᶜ⟩ ⟨ν⟩ ⟨μ.restrict A⟩
    ((HKMeasure.mk (μ.restrict A)).scaleRadius r)
  change hkDistance ⟨μ.restrict Aᶜ + μ.restrict A⟩ ⟨ν + r ^ 2 • μ.restrict A⟩ ^ 2 ≤ _ at hc
  rw [hsplit] at hc
  have hray := hkDistance_scaleRadius_same ⟨μ.restrict A⟩ 1 r
  rw [HKMeasure.scaleRadius_one] at hray
  rw [hray, mul_pow, sq_abs, Real.sq_sqrt ENNReal.toReal_nonneg] at hc
  rw [hkDistance_sq_split_unused_source hopt hA hunused]
  change _ ≤ _ + ((1 : ℝ) - r) ^ 2 * ((μ.restrict A).mass : ℝ) at hc
  exact hc.trans_eq (by ring)

end EVIPaper.LogEntropyTransport
