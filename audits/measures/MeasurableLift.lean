/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.G.ConeTestBounds

/-! Author: codex. Measurability of a cone test is equivalent to measurability on the base. -/

namespace Codex.ConeTestReview

open EVIPaper EVIPaper.PhysicalCone Set

theorem measurable_linearTest_iff {X : Type*} [MeasurableSpace X] (f : X → ℝ) :
    Measurable (linearTest f) ↔ Measurable f := by
  refine ⟨fun h ↦ ?_, measurable_linearTest⟩
  have hu := h.comp (measurable_unitLift (X := X))
  change Measurable (fun x : X ↦ (1 : ℝ) * f x) at hu
  simpa using hu

theorem lipschitz_test_fails_on_trivial_sigma :
    letI : MeasurableSpace ℚ := ⊥
    ∃ f : ℚ → ℝ, LipschitzWith 1 f ∧ (∀ x, f x ∈ Icc 0 1) ∧ ¬ Measurable (linearTest f) := by
  let _ : MeasurableSpace ℚ := ⊥
  let f : ℚ → ℝ := fun x ↦ min (dist x 0) 1
  refine ⟨f, (LipschitzWith.dist_left (0 : ℚ)).min_const 1,
    fun _ ↦ ⟨le_min dist_nonneg zero_le_one, min_le_right _ _⟩, ?_⟩
  intro hm
  have hs := (measurable_linearTest_iff f).mp hm (measurableSet_singleton (1 : ℝ))
  rcases MeasurableSpace.measurableSet_bot_iff.mp hs with he | hu
  · have h : (1 : ℚ) ∈ f ⁻¹' {1} := by norm_num [f, Rat.dist_eq]
    rw [he] at h
    exact h
  · have h : (0 : ℚ) ∈ f ⁻¹' {1} := hu.symm ▸ mem_univ _
    simp [f] at h

#print axioms measurable_linearTest_iff
#print axioms lipschitz_test_fails_on_trivial_sigma

end Codex.ConeTestReview
