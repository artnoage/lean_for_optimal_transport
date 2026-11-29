/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! Author: codex. A closed singleton in the Sierpiński space need not give
a narrowly closed set of finite measures. -/

namespace Codex.SubdomainReview

open EVIPaper MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

local instance : OpensMeasurableSpace Prop := ⟨le_top⟩

private theorem test_values (f : Prop →ᵇ ℝ) : f True = f False := by
  have h : Tendsto (fun _ : Unit ↦ True) (pure ()) (𝓝 False) := by
    rw [nhds_false]
    exact le_top
  exact tendsto_nhds_unique (tendsto_const_nhds (x := f True)) ((f.continuous.tendsto False).comp h)

theorem narrow_limit_of_dirac :
    Tendsto (fun _ : Unit ↦ FiniteMeasureOps.pointMass False) (pure ())
      (𝓝 (FiniteMeasureOps.pointMass True)) := by
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  simp only [FiniteMeasureOps.pointMass, FiniteMeasure.toMeasure_mk, integral_dirac, test_values f]
  exact tendsto_const_nhds

theorem closed_set_with_nonclosed_carried_measures :
    ∃ s : Set Prop, IsClosed s ∧ ¬IsClosed {μ : FiniteMeasure Prop | (μ : Measure Prop) sᶜ = 0} := by
  refine ⟨({True} : Set Prop)ᶜ, isOpen_singleton_true.isClosed_compl, ?_⟩
  simp only [compl_compl]
  intro hc
  have hfalse : (FiniteMeasureOps.pointMass False : Measure Prop) {True} = 0 := by
    simp [FiniteMeasureOps.pointMass]
  have htrue : (FiniteMeasureOps.pointMass True : Measure Prop) {True} = 0 :=
    hc.mem_of_tendsto narrow_limit_of_dirac (Eventually.of_forall fun _ ↦ hfalse)
  simp [FiniteMeasureOps.pointMass] at htrue

#print axioms narrow_limit_of_dirac
#print axioms closed_set_with_nonclosed_carried_measures

end Codex.SubdomainReview
