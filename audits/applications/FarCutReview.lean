/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.FarCut
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-! Author: codex. Check of the far-cut explanation before the Section 6 minimiser lemma.
On ℝ the source has masses 1 − ε and ε at 0 and 2. The target has the same masses
at 0 and 3. For the inner ball of radius 1, the point 2 is in the source tail and
outside the far set, while 3 is in the far set. Of the four possible transport pairs,
only (0, 0) and (2, 3) have finite cost. Absolute continuity of the marginals confines
each admissible plan to the four pairs. Substituting the two finite-cost pair masses
in the manuscript's LET formula (sec-prelim.tex) gives the scalar objective below.
The last theorem uses the project's cone-plan distance directly. -/

namespace FarCutReview

open EVIPaper InformationTheory MeasureTheory Set

theorem atom_locations :
    (2 : ℝ) ∉ Metric.ball 0 1 ∧ (2 : ℝ) ∈ Metric.ball 0 (1 + Real.pi / 2) ∧
    (3 : ℝ) ∉ Metric.ball 0 (1 + Real.pi / 2) ∧
    Real.pi / 2 ≤ dist (0 : ℝ) 3 ∧ Real.pi / 2 ≤ dist (2 : ℝ) 0 ∧
    dist (2 : ℝ) 3 = 1 ∧ (1 : ℝ) < Real.pi / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [Metric.mem_ball, Real.dist_eq] <;> linarith [Real.pi_gt_three, Real.pi_lt_four]

private theorem half_lt_cos_one : 1 / 2 < Real.cos 1 := by
  rw [← Real.cos_pi_div_three]
  exact Real.strictAntiOn_cos ⟨by norm_num, by linarith [Real.pi_gt_three]⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.pi_gt_three])

private theorem entropy_identity {c : ℝ} (hc : 0 < c) (t : ℝ) :
    klFun t - t * Real.log c = 1 - c + c * klFun (t / c) := by
  by_cases ht : t = 0
  · simp [ht, klFun_zero]
  · simp only [klFun_apply, Real.log_div ht hc.ne']
    field_simp
    ring

/-- The two free plan masses are (1 − ε)b at (0,0) and εt at (2,3). -/
noncomputable def planCost (ε b t : ℝ) : ℝ :=
  2 * (1 - ε) * klFun b + 2 * ε * (klFun t - t * Real.log (Real.cos 1))

/-- The optimal plan moves positive mass from 2 to 3. Deleting the atom at 3 raises
the minimum cost from 2ε(1 − cos 1) to ε. After deletion only (0,0) remains feasible,
and its plan mass is (1 − ε)b. -/
theorem moving_tail_minima {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) :
    (1, Real.cos 1) ∈ (Ici (0 : ℝ) ×ˢ Ici 0) ∧
    IsMinOn (fun p : ℝ × ℝ ↦ planCost ε p.1 p.2) (Ici 0 ×ˢ Ici 0) (1, Real.cos 1) ∧
    planCost ε 1 (Real.cos 1) = 2 * ε * (1 - Real.cos 1) ∧
    0 < ε * Real.cos 1 ∧
    IsMinOn (fun b : ℝ ↦ 2 * (1 - ε) * klFun b + ε) (Ici 0) 1 ∧
    2 * (1 - ε) * klFun 1 + ε = ε ∧ planCost ε 1 (Real.cos 1) < ε := by
  have hc : 0 < Real.cos 1 := lt_trans (by norm_num) half_lt_cos_one
  have hvalue : planCost ε 1 (Real.cos 1) = 2 * ε * (1 - Real.cos 1) := by
    simp [planCost, klFun_one, entropy_identity hc, hc.ne']
  have hnear (b : ℝ) (hb : 0 ≤ b) : 0 ≤ 2 * (1 - ε) * klFun b :=
    mul_nonneg (by linarith) (klFun_nonneg hb)
  have hfeasible : ((1 : ℝ), Real.cos 1) ∈ (Ici (0 : ℝ) ×ˢ Ici 0) := by
    change (0 : ℝ) ≤ 1 ∧ 0 ≤ Real.cos 1
    exact ⟨by norm_num, hc.le⟩
  refine ⟨hfeasible, isMinOn_iff.mpr ?_, hvalue, mul_pos hε hc,
    isMinOn_iff.mpr ?_, by simp [klFun_one], ?_⟩
  · rintro ⟨b, t⟩ ⟨hb, ht⟩
    change planCost ε 1 (Real.cos 1) ≤ planCost ε b t
    rw [hvalue, planCost, entropy_identity hc]
    have htail := mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * ε) hc.le)
      (klFun_nonneg (div_nonneg ht hc.le))
    nlinarith only [hnear b hb, htail]
  · intro b hb
    change 2 * (1 - ε) * klFun 1 + ε ≤ 2 * (1 - ε) * klFun b + ε
    rw [klFun_one, mul_zero, zero_add]
    linarith only [hnear b hb]
  · rw [hvalue]
    nlinarith only [mul_pos hε (sub_pos.mpr half_lt_cos_one)]

/-- The all-far-target case used in Sections 7 and 8 follows from the far-cut
distance inequality, even before formalising the optimal LET-plan splitting. -/
theorem all_target_far_lower_bound {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] {S F : Set X} (hS : MeasurableSet S)
    (hF : MeasurableSet F) (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y)
    (μ ν : SHKMeasure X) (hν : (ν.toProbabilityMeasure : Measure X) Fᶜ = 0) :
    let ε := ((μ.toProbabilityMeasure : Measure X) Sᶜ).toReal
    1 - ε ≤ 2 - 2 * Real.sqrt ε ∧
      2 - 2 * Real.sqrt ε ≤ hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 := by
  intro ε
  have hz : ν.toHKMeasure.toFiniteMeasure.restrict Fᶜ = 0 :=
    (FiniteMeasure.restrict_eq_zero_iff _ _).mpr ((FiniteMeasure.null_iff_toMeasure_null _ _).mpr hν)
  have hm : (ν.toProbabilityMeasure : Measure X) F = 1 := by
    simpa [hν] using measure_add_measure_compl (μ := (ν.toProbabilityMeasure : Measure X)) hF
  have h := hkDistance_farCut_sq hS hF hsep μ.toHKMeasure ν.toHKMeasure
  rw [hz, hkDistance_zero_right_sq] at h
  change ((μ.toProbabilityMeasure : Measure X) univ).toReal ≤
    hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 - ((ν.toProbabilityMeasure : Measure X) F).toReal +
      2 * Real.sqrt (((ν.toProbabilityMeasure : Measure X) F).toReal * ε) at h
  simp only [hm, measure_univ, ENNReal.toReal_one, one_mul] at h
  constructor
  · nlinarith only [sq_nonneg (1 - Real.sqrt ε), Real.sq_sqrt (show 0 ≤ ε from ENNReal.toReal_nonneg)]
  · linarith only [h]

#print axioms atom_locations
#print axioms moving_tail_minima
#print axioms all_target_far_lower_bound

end FarCutReview
