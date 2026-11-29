/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Inst.Sec7.SharpFarCut
import EVIPaper.Sec8.Powers

/- codex, 2026-11-18. Exact coefficient comparisons in the two cases of Theorem 8.9. -/
namespace FarCutBranches

theorem first_case {a ε I : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε) (hI : 7 / 8 ≤ I)
    (hcase : a * I < 2 * Real.sqrt (a * ε)) :
    0 < ε ∧ a < 4 * ε / I ^ 2 ∧ 4 * ε / I ^ 2 ≤ 256 / 49 * ε ∧ 256 / 49 * ε < 16 * ε := by
  have hIp : 0 < I := by linarith only [hI]
  have ha4 := EVIPaper.Sec7.shk_minimiser_caseA ha hε hIp hcase
  have hεp : 0 < ε := by
    by_contra! hn
    rw [le_antisymm hn hε, mul_zero, zero_div] at ha4
    exact (not_lt_of_ge ha) ha4
  have hI2 : (49 : ℝ) / 64 ≤ I ^ 2 := by nlinarith only [sq_nonneg (I - 7 / 8), hI]
  refine ⟨hεp, ha4, ?_, by linarith only [hεp]⟩
  rw [div_le_iff₀ (sq_pos_of_pos hIp)]
  nlinarith only [mul_le_mul_of_nonneg_right hI2 hε]

theorem second_case {a ε η : ℝ} (ha : 0 ≤ a) (hε : 0 ≤ ε)
    (hcase : 3 / 8 * a - Real.sqrt (a * ε) ≤ η) :
    a ≤ 64 / 9 * ε + 16 / 3 * η ∧
    64 / 9 * ε + 16 / 3 * η ≤ 16 * ε + 16 / 3 * η ∧
    (64 / 9 * ε + 16 / 3 * η = 16 * ε + 16 / 3 * η ↔ ε = 0) := by
  have hYoung : Real.sqrt (a * ε) ≤ 3 / 16 * a + 4 / 3 * ε := by
    rw [Real.sqrt_mul ha]
    nlinarith only [sq_nonneg (3 * Real.sqrt a - 8 * Real.sqrt ε),
      Real.sq_sqrt ha, Real.sq_sqrt hε]
  refine ⟨by linarith only [hcase, hYoung], by linarith only [hε], ?_⟩
  constructor <;> intro h <;> linarith only [h]

open EVIPaper MeasureTheory Set
open EVIPaper.Sec7.SharpFarCut

/-- A comparison before normalization rules out a zero retained measure in both applications. -/
theorem positive_retention {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] (μ ν : SHKMeasure X) {source keep : Set X}
    (hS : MeasurableSet source) (hK : MeasurableSet keep)
    (hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y)
    (hcos : Real.sqrt (outside μ source) < affinity μ ν) :
    (ν.toProbabilityMeasure : Measure X) keepᶜ < 1 := by
  by_contra! h
  have hfull : (ν.toProbabilityMeasure : Measure X) keepᶜ = 1 := le_antisymm prob_le_one h
  have hkeep : (ν.toProbabilityMeasure : Measure X) keep = 0 := by
    rw [← compl_compl keep, prob_compl_eq_one_sub hK.compl, hfull, tsub_self]
  let raw : HKMeasure X := ⟨ν.toHKMeasure.toFiniteMeasure.restrict keep⟩
  have hmass : HKMeasure.hkSpace.mass raw = 0 := by
    change (((ν.toProbabilityMeasure : Measure X).restrict keep) univ).toReal = 0
    rw [Measure.restrict_apply_univ, hkeep, ENNReal.toReal_zero]
  have hz : hkDistance μ.toHKMeasure raw ^ 2 = 1 := by
    change dist (SHKMeasure.sphere.toM μ) raw ^ 2 = 1
    rw [HKMeasure.hkSpace.eq_zero_of_mass_eq_zero hmass, HKMeasure.hkSpace.dist_sq_zero,
      SHKMeasure.sphere.mass_toM]
  have hfar := hkDistance_farCut_sq hS hK.compl hsep μ.toHKMeasure ν.toHKMeasure
  simp only [compl_compl] at hfar
  change hkDistance μ.toHKMeasure raw ^ 2 ≤ hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 -
    outside ν keep + 2 * Real.sqrt (outside ν keep * outside μ source) at hfar
  have ha : outside ν keep = 1 := by simp only [outside, hfull, ENNReal.toReal_one]
  have hag : affinity μ ν = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 :=
    SHKMeasure.sphere.cos_dist μ ν
  rw [hz, ha, one_mul] at hfar
  linarith only [hcos, hag, hfar]

/-- The numerical hypotheses used before forming the cut in Lemma 7.8 and Theorem 8.9. -/
theorem positive_retention_of_distance {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] (μ ν : SHKMeasure X)
    {source keep : Set X} (hS : MeasurableSet source) (hK : MeasurableSet keep)
    (hsep : ∀ x ∈ source, ∀ y ∈ keepᶜ, Real.pi / 2 ≤ dist x y)
    (hε : outside μ source < 1 / 4) (hd : dist μ ν ^ 2 < 3 / 4) :
    (ν.toProbabilityMeasure : Measure X) keepᶜ < 1 := by
  apply positive_retention μ ν hS hK hsep
  calc
    Real.sqrt (outside μ source) < Real.sqrt (1 / 4) :=
      Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hε
    _ = 1 / 2 := by norm_num
    _ < affinity μ ν := by
      unfold affinity
      linarith only [Real.one_sub_sq_div_two_le_cos (x := dist μ ν), hd]

#print axioms positive_retention_of_distance
#print axioms EVIPaper.sqrt_mass_sub_sq_le_hkDistance_sq
#print axioms EVIPaper.hkDistance_zero_right_sq
#print axioms EVIPaper.hkDistance_sq_le_mass_add
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_toM_le
#print axioms EVIPaper.Sec2.HKSpace.Sphere.dist_le_mul_dist_toM
#print axioms positive_retention
#print axioms EVIPaper.hkDistance_farCut_preimage_ball
#print axioms EVIPaper.hkDistance_farTarget_sq
#print axioms EVIPaper.hkDistance_sq_add_le
#print axioms EVIPaper.hkDistance_sq_scaleRadius
#print axioms EVIPaper.SHKMeasure.cos_dist_normalize
#print axioms first_case
#print axioms second_case
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball
#print axioms EVIPaper.Sec7.SharpFarCut.strict_decrease_iff
#print axioms EVIPaper.Sec7.SharpFarCut.shk_farcut_sharp
#print axioms EVIPaper.Sec7.shk_minimiser_caseA
#print axioms EVIPaper.Sec7.shk_minimiser_caseB
#print axioms EVIPaper.Sec8.sub_resolvent_caseA
#print axioms EVIPaper.Sec8.sub_resolvent_caseB

end FarCutBranches
