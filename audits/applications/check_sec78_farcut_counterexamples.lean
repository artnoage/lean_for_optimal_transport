/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/
import EVIPaper.Found.E.FarCut
import EVIPaper.Inst.Sec2.HKMeasure
import Mathlib.Analysis.Real.Pi.Bounds

namespace ScratchSec78FarCutAudit

open EVIPaper MeasureTheory Set
open scoped ENNReal NNReal

section PolishBase

variable {X : Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
  [CompleteSpace X] [SecondCountableTopology X]

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private lemma normalizedRestrict_compl_zero (ν : SHKMeasure X) {R : Set X} (hR : MeasurableSet R)
    (hlt : (ν.toProbabilityMeasure : Measure X) Rᶜ < 1) :
    ((ν.normalizedRestrict hR hlt).toProbabilityMeasure : Measure X) Rᶜ = 0 := by
  have h := congrArg (fun m : FiniteMeasure X ↦ (m : Measure X) Rᶜ)
    (ν.normalizedRestrict_toFiniteMeasure hR hlt)
  dsimp at h
  change ((ν.normalizedRestrict hR hlt).toHKMeasure.toFiniteMeasure : Measure X) Rᶜ = 0
  rw [h, Measure.restrict_apply hR.compl, compl_inter_self, measure_empty, mul_zero]

-- 1. Cutting the initial datum itself strictly increases SHK distance whenever 0 < ν₀(Rᶜ) < 1:
theorem cut_initial_datum_pos_dist (ν₀ : SHKMeasure X) {R : Set X} (hR : MeasurableSet R)
    (hpos : 0 < (ν₀.toProbabilityMeasure : Measure X) Rᶜ)
    (hlt : (ν₀.toProbabilityMeasure : Measure X) Rᶜ < 1) :
    dist ν₀ ν₀ < dist ν₀ (ν₀.normalizedRestrict hR hlt) := by
  rw [dist_self]
  apply dist_pos.mpr
  intro heq
  have hrc := normalizedRestrict_compl_zero ν₀ hR hlt
  rw [← heq] at hrc
  exact hpos.ne' hrc

-- 2. Separated-mass lower bound on concrete SHK²:
theorem shk_sq_ge_far_mass {R F : Set X} (hR : MeasurableSet R) (hF : MeasurableSet F)
    (hsep : ∀ x ∈ R, ∀ y ∈ F, Real.pi / 2 ≤ dist x y)
    (ν₀ σ : SHKMeasure X) (hσ : (σ.toProbabilityMeasure : Measure X) Rᶜ = 0) :
    ((ν₀.toProbabilityMeasure : Measure X) F).toReal ≤ dist ν₀ σ ^ 2 := by
  have hhk : ((ν₀.toProbabilityMeasure : Measure X) F).toReal ≤
      hkDistance σ.toHKMeasure ν₀.toHKMeasure ^ 2 := by
    change ((ν₀.toHKMeasure.toFiniteMeasure : Measure X) F).toReal ≤ _
    rw [hkDistance_farTarget_sq hR hF hsep σ.toHKMeasure ν₀.toHKMeasure hσ]
    linarith [sq_nonneg (hkDistance σ.toHKMeasure ⟨ν₀.toHKMeasure.toFiniteMeasure.restrict Fᶜ⟩)]
  have hle : hkDistance σ.toHKMeasure ν₀.toHKMeasure ≤ dist ν₀ σ := by
    rw [hkDistance_comm]
    exact SHKMeasure.sphere.dist_toM_le ν₀ σ
  exact hhk.trans (sq_le_sq' (by linarith [hkDistance_nonneg σ.toHKMeasure ν₀.toHKMeasure]) hle)

-- 3. Close competitors have positive mass on both R and Rᶜ:
theorem both_sides_positive_of_close {R F₁ F₂ : Set X}
    (hR : MeasurableSet R) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hsep₁ : ∀ x ∈ R, ∀ y ∈ F₁, Real.pi / 2 ≤ dist x y)
    (hsep₂ : ∀ x ∈ Rᶜ, ∀ y ∈ F₂, Real.pi / 2 ≤ dist x y)
    (ν₀ μ : SHKMeasure X) {s τ c : ℝ} (hτ : 0 < τ)
    (hF₁_mass : s ≤ ((ν₀.toProbabilityMeasure : Measure X) F₁).toReal)
    (hF₂_mass : 1 - s ≤ ((ν₀.toProbabilityMeasure : Measure X) F₂).toReal)
    (hs_tau : s / (2 * τ) = 2 * c) (h1s_tau : 2 * c < (1 - s) / (2 * τ))
    (hdist_lt : dist ν₀ μ ^ 2 / (2 * τ) < 2 * c) :
    0 < (μ.toProbabilityMeasure : Measure X) Rᶜ ∧ (μ.toProbabilityMeasure : Measure X) Rᶜ < 1 := by
  constructor
  · apply pos_iff_ne_zero.mpr
    intro h0
    have hge : s ≤ dist ν₀ μ ^ 2 :=
      hF₁_mass.trans (shk_sq_ge_far_mass hR hF₁ hsep₁ ν₀ μ h0)
    have hdiv : s / (2 * τ) ≤ dist ν₀ μ ^ 2 / (2 * τ) := div_le_div_of_nonneg_right hge (by positivity)
    linarith
  · apply lt_of_le_of_ne prob_le_one
    intro heq1
    have hR0 : (μ.toProbabilityMeasure : Measure X) Rᶜᶜ = 0 := by
      rw [compl_compl]
      exact (prob_compl_eq_one_iff hR).mp heq1
    have hge : 1 - s ≤ dist ν₀ μ ^ 2 :=
      hF₂_mass.trans (shk_sq_ge_far_mass hR.compl hF₂ hsep₂ ν₀ μ hR0)
    have hdiv : (1 - s) / (2 * τ) ≤ dist ν₀ μ ^ 2 / (2 * τ) :=
      div_le_div_of_nonneg_right hge (by positivity)
    linarith

-- 4. Normalized cut strictly increases both SHK distance and total cost J for finite nonnegative energy:
theorem normalizedRestrict_strictly_increases_dist_and_cost {R F₁ F₂ : Set X}
    (hR : MeasurableSet R) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    (hsep₁ : ∀ x ∈ R, ∀ y ∈ F₁, Real.pi / 2 ≤ dist x y)
    (hsep₂ : ∀ x ∈ Rᶜ, ∀ y ∈ F₂, Real.pi / 2 ≤ dist x y)
    (ν₀ μ : SHKMeasure X) {s τ c : ℝ} (hτ : 0 < τ)
    (hF₁_mass : s ≤ ((ν₀.toProbabilityMeasure : Measure X) F₁).toReal)
    (hF₂_mass : 1 - s ≤ ((ν₀.toProbabilityMeasure : Measure X) F₂).toReal)
    (hs_tau : s / (2 * τ) = 2 * c) (h1s_tau : 2 * c < (1 - s) / (2 * τ))
    (E : SHKMeasure X → ℝ) (hE_μ : 0 ≤ E μ)
    (hJ_lt : dist ν₀ μ ^ 2 / (2 * τ) + E μ < 2 * c) :
    ∃ (hlt : (μ.toProbabilityMeasure : Measure X) Rᶜ < 1),
      dist ν₀ μ < dist ν₀ (μ.normalizedRestrict hR hlt) ∧
      (0 ≤ E (μ.normalizedRestrict hR hlt) →
        dist ν₀ μ ^ 2 / (2 * τ) + E μ <
          dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 / (2 * τ) + E (μ.normalizedRestrict hR hlt)) := by
  have hdist_lt : dist ν₀ μ ^ 2 / (2 * τ) < 2 * c := by linarith
  obtain ⟨_, hlt⟩ := both_sides_positive_of_close hR hF₁ hF₂ hsep₁ hsep₂ ν₀ μ hτ
    hF₁_mass hF₂_mass hs_tau h1s_tau hdist_lt
  refine ⟨hlt, ?_, ?_⟩
  · have hcut_sq : s ≤ dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 :=
      hF₁_mass.trans (shk_sq_ge_far_mass hR hF₁ hsep₁ ν₀ (μ.normalizedRestrict hR hlt)
        (normalizedRestrict_compl_zero μ hR hlt))
    have hcut_div : 2 * c ≤ dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 / (2 * τ) := by
      rw [← hs_tau]
      exact div_le_div_of_nonneg_right hcut_sq (by positivity)
    have hsq_lt : dist ν₀ μ ^ 2 < dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 := by
      have hpos_den : 0 < 2 * τ := by positivity
      exact (div_lt_div_iff_of_pos_right hpos_den).mp (hdist_lt.trans_le hcut_div)
    nlinarith [dist_nonneg (x := ν₀) (y := μ), dist_nonneg (x := ν₀) (y := μ.normalizedRestrict hR hlt)]
  · intro hE_cut
    have hcut_sq : s ≤ dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 :=
      hF₁_mass.trans (shk_sq_ge_far_mass hR hF₁ hsep₁ ν₀ (μ.normalizedRestrict hR hlt)
        (normalizedRestrict_compl_zero μ hR hlt))
    have hcut_div : 2 * c ≤ dist ν₀ (μ.normalizedRestrict hR hlt) ^ 2 / (2 * τ) := by
      rw [← hs_tau]
      exact div_le_div_of_nonneg_right hcut_sq (by positivity)
    linarith

end PolishBase

-- 5. Interval separations on ℝ for R = B_{1 + π/2}(0), F₁ = [5, 6], F₂ = [-1/2, 1/2]:
theorem interval_separations :
    let R : Set ℝ := Metric.ball 0 (1 + Real.pi / 2)
    (∀ x ∈ R, ∀ y ∈ Icc (5 : ℝ) 6, Real.pi / 2 ≤ dist x y) ∧
      (∀ x ∈ Rᶜ, ∀ y ∈ Icc (-1 / 2 : ℝ) (1 / 2), Real.pi / 2 ≤ dist x y) := by
  refine ⟨?_, ?_⟩
  · intro x hx y ⟨hy5, _⟩
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
    rw [Real.dist_eq, abs_sub_comm]
    have hx_upper : x < 1 + Real.pi / 2 := (abs_lt.mp hx).2
    have hdiff : Real.pi / 2 ≤ y - x := by linarith [Real.pi_lt_four]
    exact hdiff.trans (le_abs_self _)
  · intro x hx y ⟨hy_lo, hy_hi⟩
    simp only [mem_compl_iff, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt] at hx
    rw [Real.dist_eq]
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hx
      have hdiff : Real.pi / 2 ≤ x - y := by linarith
      exact hdiff.trans (le_abs_self _)
    · rw [abs_of_neg hx0] at hx
      have hdiff : Real.pi / 2 ≤ y - x := by linarith
      rw [abs_sub_comm]
      exact hdiff.trans (le_abs_self _)

-- 6. Step-size and threshold arithmetic for 0 < s ≤ 1 / 256, c = (1 - s)^2 + s^2, τ = s / (4c):
theorem step_size_arithmetic {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 256) :
    let c : ℝ := (1 - s) ^ 2 + s ^ 2
    let τ : ℝ := s / (4 * c)
    0 < c ∧ c < 2 * c ∧ 0 < τ ∧ (2 : ℝ) ^ (2 + 6) * τ * c ≤ 1 ∧
      s / (2 * τ) = 2 * c ∧ 2 * c < (1 - s) / (2 * τ) := by
  intro c τ
  have hc : 0 < c := by dsimp [c]; nlinarith
  have hτ : 0 < τ := div_pos hs0 (by positivity)
  have hst : s / (2 * τ) = 2 * c := by
    dsimp [τ]
    field_simp [hc.ne', hs0.ne']
    ring
  have h1st : 2 * c < (1 - s) / (2 * τ) := by
    rw [← hst]
    exact div_lt_div_of_pos_right (by linarith) (by positivity)
  have hstep : (2 : ℝ) ^ (2 + 6) * τ * c ≤ 1 := by
    have heq : (2 : ℝ) ^ (2 + 6) * τ * c = 64 * s := by
      dsimp [τ]
      field_simp [hc.ne']
      norm_num
    linarith
  exact ⟨hc, by linarith, hτ, hstep, hst, h1st⟩

#print axioms cut_initial_datum_pos_dist
#print axioms shk_sq_ge_far_mass
#print axioms both_sides_positive_of_close
#print axioms normalizedRestrict_strictly_increases_dist_and_cost
#print axioms interval_separations
#print axioms step_size_arithmetic

end ScratchSec78FarCutAudit
