/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper

/-! codex. Independent checks for a referee report on Appendix A. -/

namespace Codex.GuardScope

open EVIPaper MeasureTheory Set

/-- The actual cone is available before any reference measure or energy is chosen. -/
noncomputable def bareCone (X : Type*) [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [Nonempty X] :
    Sec2.MetricCone (SHKMeasure X) (HKMeasure X) :=
  SHKMeasure.metricCone

/-- Probability mass p can pay an arbitrarily large energy cost per unit mass.
Every block of measure at least p/t then has negative integral at least one. -/
theorem negative_block {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (hslope : Sec2.slopeZero E = ⊥) {p : ℝ} (hp : 0 < p) :
    ∃ t : ℝ, 0 < t ∧ ∀ M : ℝ, p / t ≤ M → 1 ≤ -E (p / M) * M := by
  have hinf : (⨅ t : Ioi (0 : ℝ), ((E t / t : ℝ) : EReal)) < ((-(1 / p) : ℝ) : EReal) := by
    change Sec2.slopeZero E < _
    rw [hslope]
    exact EReal.bot_lt_coe _
  obtain ⟨t, ht⟩ := iInf_lt_iff.mp hinf
  have ht' : E (t : ℝ) / t < -(1 / p) := EReal.coe_lt_coe_iff.mp ht
  refine ⟨t, t.2, ?_⟩
  intro M hsize
  have hM : 0 < M := (div_pos hp t.2).trans_le hsize
  have hc : p / M ≤ (t : ℝ) := (div_le_iff₀ hM).mpr (by
    simpa only [mul_comm] using (div_le_iff₀ t.2).mp hsize)
  have hratio := (hE.quotient_mono (div_pos hp hM) hc).trans ht'.le
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (div_pos hp hM)).mp hratio) hM.le
  have hcancel : -(1 / p) * (p / M) * M = -1 := by field_simp
  rw [hcancel] at h
  linarith

#print axioms bareCone
#print axioms negative_block

end Codex.GuardScope
