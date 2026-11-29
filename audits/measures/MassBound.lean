/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.NarrowContinuity
import EVIPaper.Found.M.FinitePlans

/-! Author: codex. The mass estimate in the proof of LMS18 Theorem 7.15. -/

namespace LMS18TopologyReview

open EVIPaper Filter MeasureTheory Set
open scoped Topology

/-- Both limsups in the source's mass estimate equal the limiting mass. -/
theorem mass_limsups {X : Type*} [MeasurableSpace X] [Dist X]
    (μs : ℕ → HKMeasure X) (μ : HKMeasure X)
    (hc : Tendsto (fun n ↦ hkDistance (μs n) μ) atTop (𝓝 0)) :
    limsup (fun n ↦ ((μs n).toFiniteMeasure.mass : ℝ)) atTop = (μ.toFiniteMeasure.mass : ℝ) ∧
      limsup (fun n ↦ (hkDistance (μs n) μ + hkDistance μ ⟨0⟩) ^ 2) atTop =
        (μ.toFiniteMeasure.mass : ℝ) := by
  constructor
  · exact (NNReal.tendsto_coe.mpr (tendsto_mass_of_hkDistance_tendsto_zero hc)).limsup_eq
  · calc
      _ = ((μ.toFiniteMeasure : Measure X) univ).toReal := by
        simpa only [zero_add, hkDistance_zero_right_sq] using
          ((hc.add_const (hkDistance μ ⟨0⟩)).pow 2).limsup_eq
      _ = _ := by
        rw [← FiniteMeasure.ennreal_mass]
        rfl

/-- A sequence with unit limiting mass has squared expression four at its first term. -/
theorem first_term_at_unit_atom :
    let μ : HKMeasure ℝ := ⟨FiniteMeasureOps.pointMass 0⟩
    let μs : ℕ → HKMeasure ℝ := fun n ↦ if n = 0 then ⟨0⟩ else μ
    Tendsto (fun n ↦ hkDistance (μs n) μ) atTop (𝓝 0) ∧
      (hkDistance (μs 0) μ + hkDistance μ ⟨0⟩) ^ 2 = 4 ∧
        ((μ.toFiniteMeasure : Measure ℝ) univ).toReal = 1 := by
  dsimp only
  constructor
  · apply (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ))).congr'
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    simp [show n ≠ 0 by omega, hkDistance_self]
  · norm_num [hkDistance_zero_left, hkDistance_zero_right, FiniteMeasureOps.pointMass]

#print axioms mass_limsups
#print axioms first_term_at_unit_atom

end LMS18TopologyReview
