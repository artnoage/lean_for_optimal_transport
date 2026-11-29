/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec7.ConvexSHKTightFlow

/-! Regression cases for normalized restrictions and uniform spherical rates. Author: codex. -/

namespace EVIPaper.SHKBallExhaustionChecks

open MeasureTheory Set Sec6 Sec7

private noncomputable def atom (x : ℝ) : SHKMeasure ℝ := ⟨⟨Measure.dirac x, inferInstance⟩⟩

/-- All the mass is discarded. The conditional probability uses the anchor in the ball. -/
theorem zero_retained_atom :
    shkExhaustionTrunc (g := fun x : ℝ ↦ ‖x‖) continuous_norm.measurable 0 1 (atom 2) = atom 0 := by
  apply shkExhaustionTrunc_of_zero_retained
  change Measure.dirac (2 : ℝ) (hkExhaustionSet (fun x : ℝ ↦ ‖x‖) 1) = 0
  rw [Measure.dirac_apply' _ (isClosed_hkExhaustionSet continuous_norm 1).measurableSet]
  apply indicator_of_notMem
  change ¬ ‖(2 : ℝ)‖ ≤ 1
  norm_num [Real.norm_eq_abs]

/-- The comparison constant vanishes for equal endpoint slopes, including at time zero. -/
theorem zero_oscillation (T lam : ℝ) : shkExhaustionRateConstant T lam 0 = 0 := by
  simp [shkExhaustionRateConstant]

/-- The empty closed convex domain is also covered by the geodesicity construction. -/
theorem empty_domain_geodesic :
    letI := (isClosed_empty : IsClosed (∅ : Set ℝ)).completeSpace_coe
    Sec2.GeodesicSpace (SHKMeasure (∅ : Set ℝ)) :=
  Sec2.shk_geodesicSpace_closed_convex isClosed_empty (convex_empty : Convex ℝ (∅ : Set ℝ))

end EVIPaper.SHKBallExhaustionChecks
