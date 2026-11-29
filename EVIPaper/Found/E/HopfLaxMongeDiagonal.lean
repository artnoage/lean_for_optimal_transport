module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HopfLaxMongeSolution
public import EVIPaper.Found.E.LETTightOptimality

/-! codex. A stationary step is transported by the identity with unit growth.
The logarithmic certificate at equal endpoints also applies to the zero measure. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Filter Set
open scoped Topology NNReal ENNReal

/-- The zero logarithmic potentials are mutually tight and optimal on equal endpoints. -/
theorem isTightOptimalDualPair_zero_self {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (μ : FiniteMeasure X) {τ : ℝ} (hτ : 0 < τ) :
    IsTightOptimalDualPair μ μ τ (fun _ ↦ 0) (fun _ ↦ 0) := by
  let z := fun _ : X ↦ (0 : EReal)
  have hadm (x y : X) (hd : dist x y < Real.pi / 2) :
      z y ≤ z x + ((-Real.log (Real.cos (dist x y)) / τ : ℝ) : EReal) := by
    have hc := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, dist_nonneg (x := x) (y := y)], hd⟩
    change (0 : EReal) ≤ 0 + _
    rw [zero_add, EReal.coe_nonneg]
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos hc.le (Real.cos_le_one _))) hτ.le
  have hb := (logBackward_le_iff τ z z).mpr hadm
  have hf := (le_logForward_iff τ z z).mpr hadm
  refine ⟨⟨measurable_const, measurable_const, ?_, ?_, hadm, ?_, ?_, ?_⟩,
    le_antisymm (self_le_logBackward τ z) hb, le_antisymm hf (logForward_le_self τ z)⟩ <;>
    simp [dualSourcePotential, dualTargetPotential, dualSourceFactor, dualTargetFactor,
      hkDistance_self, measure_lt_top]

/-- At zero displacement the identity and unit radius give the unique cone-valued solution.
The ordinary minimizing LET measure is carried by the diagonal. -/
theorem uniqueMongeSolution_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : FiniteMeasure E) : IsUniqueMongeSolution μ μ id (fun _ ↦ 1) := by
  let z := fun _ : E ↦ (0 : EReal)
  have h : IsBorelOptimalDualPair μ μ 1 z z :=
    (isTightOptimalDualPair_zero_self μ zero_lt_one).toIsBorelOptimalDualPair
  have hreg : LogMongeRegularOn z univ := by
    intro x _
    exact ⟨Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_top 0, EReal.coe_ne_bot 0⟩,
      differentiableAt_const _⟩
  obtain ⟨π, _, hmin⟩ := exists_ordinaryPlan_minimizes μ μ
  have hfar := (h.farTarget_null_iff_lt_top zero_lt_one π (fun ρ ↦ hmin ρ.1)).mpr
    (Eventually.of_forall fun _ ↦ EReal.coe_lt_top 0)
  have sol := h.uniqueMongeSolution_logMonge zero_lt_one MeasurableSet.univ
    (Eventually.of_forall fun _ ↦ mem_univ _) hreg hfar
  apply sol.of_congr_ae
  · filter_upwards [] with x
    simp [logMongeTarget, z, gradient]
  · filter_upwards [] with x
    simp [logMongeGrowth, z, dualSourceFactor, gradient]

end EVIPaper.LogEntropyTransport
