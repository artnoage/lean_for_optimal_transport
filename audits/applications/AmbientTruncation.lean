/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec2.TruncationRecovery

/-! codex. Appendix A, Lemma 2.21, with the manuscript's ambient centre of truncation. -/

namespace Codex.AmbientTruncation

open EVIPaper MeasureTheory Set Filter
open scoped Topology

/-- Restricting to ambient closed balls recovers the distance and the signed energy on the
subdomain even when the centre lies outside it. The energy guard concerns this measure alone. -/
theorem recovery {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (Ω : Set Y) (o : Y) {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (reference : Measure Ω) [SigmaFinite reference] (μ : HKMeasure Ω)
    (hneg : energyNegative E reference μ ≠ ⊤) :
    let B := fun R : ℝ ↦ (Subtype.val : Ω → Y) ⁻¹' Metric.closedBall o R
    let hs : ∀ R : ℝ, MeasurableSet (B R) := fun _ ↦
      Metric.isClosed_closedBall.measurableSet.preimage measurable_subtype_coe
    Tendsto (fun R ↦ hkDistance μ ⟨μ.toFiniteMeasure.restrict (B R)⟩) atTop (𝓝 0) ∧
      Tendsto (fun R ↦ relaxedEnergy E hE reference ⟨μ.toFiniteMeasure.restrict (B R)⟩
        (ne_top_of_le_ne_top hneg (energyNegative_restrict_le E hE.map_zero reference μ (hs R))))
        atTop (𝓝 (relaxedEnergy E hE reference μ hneg)) := by
  intro B hs
  have hm : Monotone B := fun _ _ hR ↦ preimage_mono (Metric.closedBall_subset_closedBall hR)
  have hcover : ⋃ R, B R = univ := eq_univ_of_forall fun x ↦
    mem_iUnion.mpr ⟨dist (x : Y) o, Metric.mem_closedBall.mpr le_rfl⟩
  exact ⟨hkDistance_tendsto_restrict μ hm hs hcover,
    relaxedEnergy_tendsto_restrict hE reference μ hneg hm hs hcover⟩

#print axioms recovery

end Codex.AmbientTruncation
