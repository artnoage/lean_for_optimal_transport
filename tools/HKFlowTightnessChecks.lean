/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec6.ConvexHKTightFlow
import EVIPaper.Sec6.HKMeasureExhaustion

/-! codex. Test the two endpoints of the cutoff, a zero initial radius, and an external center. -/

namespace HKFlowTightnessChecks

open EVIPaper MeasureTheory Metric Set

theorem cutoff_at_inner_and_outer_boundary :
    (∫ x, radialTailCutoff 2 (fun z : ℝ ↦ |z|) x ∂Measure.dirac 1) = 0 ∧
    (∫ x, radialTailCutoff 2 (fun z : ℝ ↦ |z|) x ∂Measure.dirac 2) = 1 := by
  have hc : Continuous (radialTailCutoff 2 (fun z : ℝ ↦ |z|)) :=
    (radialTailCutoff_lipschitzWith (by norm_num) (lipschitzWith_one_norm (E := ℝ))).continuous
  rw [integral_dirac' _ _ hc.stronglyMeasurable, integral_dirac' _ _ hc.stronglyMeasurable]
  norm_num [radialTailCutoff]

theorem zero_radius_counterexample :
    (Measure.dirac (0 : ℝ)).real (ball (0 : ℝ) 0)ᶜ = 1 ∧ ¬ ((1 : ℝ) ≤ 0 / 0) := by
  simp [Measure.real]

theorem external_center :
    {x : Icc (1 : ℝ) 3 | (2 : ℝ) ≤ ‖(x : ℝ)‖} =
      (Subtype.val : Icc (1 : ℝ) 3 → ℝ) ⁻¹' (ball 0 2)ᶜ :=
  Sec6.hk_subdomain_norm_outer_eq _ _

end HKFlowTightnessChecks
