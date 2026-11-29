module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETFarTarget
import Mathlib.Tactic

/-! Multiplying the target of a finite ordinary plan on a measurable set changes
only the corresponding marginal entropy. Both signs of the variation are allowed.
Author: codex. -/

@[expose] public section

noncomputable section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory InformationTheory Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X]

/-- Multiply the mass on one set, keeping the complementary restriction. -/
def scaleTargetOn (ν : FiniteMeasure X) (A : Set X) (c : ℝ≥0) : FiniteMeasure X :=
  ν.restrict Aᶜ + c • ν.restrict A

private theorem klDiv_scale_on (σ ν : Measure X) [IsFiniteMeasure σ] [IsFiniteMeasure ν]
    {A : Set X} (hA : MeasurableSet A) {c : ℝ≥0} (hc : c ≠ 0) (h : klDiv σ ν ≠ ⊤) :
    let νc := ν.restrict Aᶜ + c • ν.restrict A
    klDiv σ νc ≠ ⊤ ∧ (klDiv σ νc).toReal =
      (klDiv σ ν).toReal + (c - 1) * ν.real A - Real.log c * σ.real A := by
  intro νc
  have base := klDiv_restrict_add_compl σ ν hA
  have fin := ENNReal.add_ne_top.mp (base ▸ h)
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp fin.1
  have fin' : klDiv (σ.restrict A) (c • ν.restrict A) ≠ ⊤ := by
    suffices hi' : Integrable (llr (σ.restrict A) (c • ν.restrict A)) (σ.restrict A) from
      klDiv_ne_top (hac.smul_right (by simpa using hc)) hi'
    rw [integrable_congr (llr_smul_nnreal_right hac c (by simpa using hc))]
    fun_prop
  have onA : νc.restrict A = c • ν.restrict A := by
    simp [νc, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA]
  have offA : νc.restrict Aᶜ = ν.restrict Aᶜ := by
    simp [νc, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_restrict hA.compl]
  have pert := klDiv_restrict_add_compl σ νc hA
  rw [onA, offA] at pert
  refine ⟨pert ▸ ENNReal.add_ne_top.mpr ⟨fin', fin.2⟩, ?_⟩
  rw [← pert, ← base, ENNReal.toReal_add fin' fin.2, ENNReal.toReal_add fin.1 fin.2,
    toReal_klDiv_smul_right hac hi hc]
  simp only [measureReal_def, Measure.restrict_apply_univ]
  ring

/-- Exact two-sided variation of the finite ordinary objective when only the target
mass on a measurable set is scaled. The original plan may have singular marginals
relative to a separate reference for the energy. -/
theorem objective_scaleTargetOn [Dist X] {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    {A : Set X} (hA : MeasurableSet A) {c : ℝ≥0} (hc : c ≠ 0)
    (h : objective μ ν γ ≠ ⊤) :
    objective μ (scaleTargetOn ν A c) γ ≠ ⊤ ∧
    (objective μ (scaleTargetOn ν A c) γ).toReal = (objective μ ν γ).toReal +
      (c - 1) * ν.toMeasure.real A - Real.log c * γ.toMeasure.snd.real A := by
  unfold objective at *
  obtain ⟨hkl, hcost⟩ := ENNReal.add_ne_top.mp h
  obtain ⟨hsrc, htgt⟩ := ENNReal.add_ne_top.mp hkl
  obtain ⟨hnew, hval⟩ := klDiv_scale_on γ.toMeasure.snd ν.toMeasure hA hc htgt
  change klDiv γ.toMeasure.snd ((scaleTargetOn ν A c).toMeasure) ≠ ⊤ at hnew
  change (klDiv γ.toMeasure.snd ((scaleTargetOn ν A c).toMeasure)).toReal = _ at hval
  have hboth := ENNReal.add_ne_top.mpr ⟨hsrc, hnew⟩
  refine ⟨ENNReal.add_ne_top.mpr ⟨hboth, hcost⟩, ?_⟩
  rw [ENNReal.toReal_add hboth hcost, ENNReal.toReal_add hkl hcost,
    ENNReal.toReal_add hsrc hnew, ENNReal.toReal_add hsrc htgt, hval]
  ring

/-- Scaling the source restriction at a fixed plan changes only the first
marginal entropy. This allows a fraction of that source to travel diagonally. -/
theorem objective_scaleSourceOn [Dist X] {μ ν : FiniteMeasure X} {γ : FiniteMeasure (X × X)}
    {A : Set X} (hA : MeasurableSet A) {c : ℝ≥0} (hc : c ≠ 0)
    (h : objective μ ν γ ≠ ⊤) :
    objective (scaleTargetOn μ A c) ν γ ≠ ⊤ ∧
    (objective (scaleTargetOn μ A c) ν γ).toReal = (objective μ ν γ).toReal +
      (c - 1) * μ.toMeasure.real A - Real.log c * γ.toMeasure.fst.real A := by
  unfold objective at *
  obtain ⟨hkl, hcost⟩ := ENNReal.add_ne_top.mp h
  obtain ⟨hsrc, htgt⟩ := ENNReal.add_ne_top.mp hkl
  obtain ⟨hnew, hval⟩ := klDiv_scale_on γ.toMeasure.fst μ.toMeasure hA hc hsrc
  change klDiv γ.toMeasure.fst (scaleTargetOn μ A c).toMeasure ≠ ⊤ at hnew
  change (klDiv γ.toMeasure.fst (scaleTargetOn μ A c).toMeasure).toReal = _ at hval
  have hboth := ENNReal.add_ne_top.mpr ⟨hnew, htgt⟩
  refine ⟨ENNReal.add_ne_top.mpr ⟨hboth, hcost⟩, ?_⟩
  rw [ENNReal.toReal_add hboth hcost, ENNReal.toReal_add hkl hcost,
    ENNReal.toReal_add hnew htgt, ENNReal.toReal_add hsrc htgt, hval]
  ring

end EVIPaper.LogEntropyTransport
