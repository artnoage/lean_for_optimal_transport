module

/- Written by codex. -/

public import GradientFlows.Ch2.DiscreteCompactness

/-!
# The variational setting under the metric-space compactness assumptions of AGS §2.1
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology
open scoped ENNReal

variable {X : Type*} [mX : MetricSpace X] {σ : TopologicalSpace X} {φ : X → EReal}

/-- Lower semicontinuity along bounded, weakly convergent sequences implies metric lower
semicontinuity: every convergent metric sequence is bounded and converges weakly. -/
theorem SeqLSCOnBounded.metric_lowerSemicontinuous (hls : SeqLSCOnBounded σ φ)
    (hσ : IsCompatibleTopology σ) :
    @LowerSemicontinuous X EReal mX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ φ := by
  let : TopologicalSpace X := mX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  apply isSeqClosed_iff_isClosed.mp
  intro v x hv hx
  have hbounded : SeqBounded v := Metric.isBounded_range_iff.mp (Metric.isBounded_range_of_tendsto v hx)
  exact (hls hbounded (hx.mono_right (nhds_mono hσ.le))).trans <|
    liminf_le_of_frequently_le' (Eventually.of_forall hv).frequently

/-- The standing variational hypotheses, with a real lower bound above any prescribed
subcritical mesh, follow from Assumptions 2.1a,c and the definition of `tauStar`. -/
theorem exists_deGiorgiSetting_of_lt_tauStar (hσ : IsCompatibleTopology σ)
    (hls : SeqLSCOnBounded σ φ) (hc : SeqCompactBoundedSublevels σ φ) {p δ : ℝ}
    (hp : 1 < p) (hδ : 0 ≤ δ) (hstar : ENNReal.ofReal δ < tauStar φ p) :
    ∃ (τs : ℝ) (us : X) (m : ℝ), δ < τs ∧ DeGiorgiSetting φ p τs us m := by
  obtain ⟨τs, hδτ, us, hbot⟩ := exists_lt_of_lt_tauStar hstar
  obtain ⟨m, hm⟩ := exists_coe_le_of_bot_lt hbot
  have hτ := hδ.trans_lt hδτ
  have hco : IsCoercive φ p := ⟨τs, hτ, us, hbot⟩
  refine ⟨τs, us, m, hδτ, hls.metric_lowerSemicontinuous hσ, hco.neverBot, hp, hτ, hm, ?_⟩
  intro u τ hτ'
  apply resolvent_nonempty hσ hls hc hp hτ'.1 _ u
  exact ((ENNReal.ofReal_lt_ofReal_iff hτ).mpr hτ'.2).trans_le <|
    le_iSup_of_le τs <| le_iSup_of_le hτ <| le_iSup_of_le ⟨us, hbot⟩ le_rfl

theorem IsCoercive.tauStar_pos {p : ℝ} (h : IsCoercive φ p) : 0 < tauStar φ p := by
  obtain ⟨τ, hτ, u, hu⟩ := h
  exact (ENNReal.ofReal_pos.mpr hτ).trans_le <| le_iSup_of_le τ <| le_iSup_of_le hτ <|
    le_iSup_of_le ⟨u, hu⟩ le_rfl

end GradientFlows
