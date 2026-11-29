module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.SublevelAction
public import EVIPaper.Sec8.SublevelIncrement
public import EVIPaper.Sec8.MetricSpeed

/-!
# Regularity of EVI curves on a sublevel

The regularity clause of Lemma `sub:restrict` uses only the base solution, lower
semicontinuity, and the exclusion of the value `⊥` for the energy.

Author: codex.
-/

@[expose] public section

namespace EVIPaper.Sec8.IsBaseSolution

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2
open scoped NNReal ENNReal

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {C κ : ℝ} {u : ℝ → X}

/-- **Lemma `sub:restrict`, positive-time Lipschitz estimate.** On `[a,b]`, `sublevelLipschitzBound` gives
an explicit constant, including its dependence on the horizon for negative curvature. (codex) -/
theorem sub_restrict_lipschitzOn (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {a b : ℝ} (ha : 0 < a) :
    LipschitzOnWith
      (sublevelLipschitzBound (fun t ↦ (φ (u t)).toReal) (max (-κ) 0) a b).toNNReal u
      (Icc a b) := by
  apply lipschitzOnWith_of_integral_increment (le_max_right _ _) ha h.continuousOn
    (h.realEnergy_antitoneOn hbot hlsc)
  · intro s t d hs hst hd
    apply ((h.shift hbot hlsc hd.le).dist_le hbot hlsc h hs hst).trans
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.mpr hst)))
      dist_nonneg
  · intro d hd
    exact h.integral_increment_dist_sq_le hbot hlsc (by positivity) (by linarith) hd

/-- The restriction of a base solution to positive time is locally Lipschitz. -/
theorem sub_restrict_locallyLipschitzOn (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) : LocallyLipschitzOn (Ioi 0) u := by
  intro t ht
  have ht' : 0 < t := ht
  exact ⟨_, Icc (t / 2) (t + 1), mem_nhdsWithin_of_mem_nhds
    (Icc_mem_nhds (by linarith) (lt_add_one t)), h.sub_restrict_lipschitzOn hbot hlsc
      (by positivity)⟩

/-- For nonnegative EVI constant the explicit bound at `a > 0` works on the whole tail. -/
theorem sub_restrict_lipschitzOn_Ici (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hκ : 0 ≤ κ) {a : ℝ} (ha : 0 < a) :
    LipschitzOnWith
      (sublevelLipschitzBound (fun t ↦ (φ (u t)).toReal) 0 a a).toNNReal u (Ici a) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have H := (h.sub_restrict_lipschitzOn hbot hlsc (b := max x y) ha).dist_le_mul x
    ⟨hx, le_max_left _ _⟩ y ⟨hy, le_max_right _ _⟩
  simpa only [max_eq_right (neg_nonpos.mpr hκ), sublevelLipschitzBound, zero_mul] using H

/-- A base solution meets the positive-time interval hypothesis of the metric-speed theorem. -/
theorem lipschitzOnPositiveIntervals (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) : LipschitzOnPositiveIntervals u :=
  fun _ _ ha _ ↦ ⟨_, h.sub_restrict_lipschitzOn hbot hlsc ha⟩

/-- **Lemma `sub:restrict`, metric derivative.** The two-sided metric derivative exists almost
everywhere in positive time and equals the Borel representative `metricSpeed u`. -/
theorem sub_restrict_ae_metricSpeed (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) :
    ∀ᵐ t : ℝ, 0 < t → Tendsto (fun d : ℝ ↦ dist (u (t + d)) (u t) / |d|)
      (𝓝[≠] 0) (𝓝 (metricSpeed u t)) :=
  ae_tendsto_metricSpeed (h.lipschitzOnPositiveIntervals hbot hlsc)

/-- **Lemma `sub:restrict`, action–energy inequality.** The metric speed is square-integrable
on `(s,T]` and its quadratic action is bounded by the drop of real energy. Both `s = 0` and
the degenerate interval are included. -/
theorem sub_restrict_action (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    MemLp (metricSpeed u) 2 (volume.restrict (Ioc s T)) ∧
      ∫ r in s..T, metricSpeed u r ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal := by
  have hL := h.lipschitzOnPositiveIntervals hbot hlsc
  exact action_of_integral_increment hs hsT h.continuousOn (metricSpeed_measurable hL)
    (sub_nonneg.mpr (h.realEnergy_antitoneOn hbot hlsc hs (hs.trans hsT) hsT))
    (h.realEnergy_continuousWithinAt_right hbot hlsc (hs.trans hsT))
    (ae_tendsto_forward_metricSpeed hL) (fun _ hd ↦ h.integral_increment_dist_sq_le hbot hlsc
      hs hsT hd)

/-- The metric speed is integrable up to the initial time. -/
theorem sub_restrict_intervalIntegrable_metricSpeed (h : IsBaseSolution φ C κ u)
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    IntervalIntegrable (metricSpeed u) volume s T :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hsT).2
    ((h.sub_restrict_action hbot hlsc hs hsT).1.integrable (by norm_num))

/-- **Lemma `sub:restrict`, upper gradient.** The integral of the metric speed controls the
distance between any two times in `[0,∞)`. -/
theorem sub_restrict_dist_le_integral (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {s T : ℝ} (hs : 0 ≤ s) (hsT : s ≤ T) :
    dist (u s) (u T) ≤ ∫ r in s..T, metricSpeed u r := by
  have hL := h.lipschitzOnPositiveIntervals hbot hlsc
  obtain rfl | hs := hs.eq_or_lt
  · exact dist_zero_le_integral_of_pos hsT h.startsAt
      (h.sub_restrict_intervalIntegrable_metricSpeed hbot hlsc le_rfl hsT) (metricSpeed_nonneg u)
      (fun _ hr hrT ↦ dist_le_integral_metricSpeed hL hr hrT)
  · exact dist_le_integral_metricSpeed hL hs hsT

/-- **Lemma `sub:restrict`, `AC²` on every finite interval from zero.** The curve is absolutely
continuous in Mathlib's sense. Its specified `L²` upper gradient is the metric derivative
from `sub_restrict_ae_metricSpeed`. -/
theorem sub_restrict_ac2 (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval u 0 T ∧ MemLp (metricSpeed u) 2 (volume.restrict (Ioc 0 T)) ∧
      ∀ a ∈ Icc 0 T, ∀ b ∈ Icc 0 T, a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, metricSpeed u r := by
  have hupper (a : ℝ) (ha : a ∈ Icc 0 T) (b : ℝ) (_ : b ∈ Icc 0 T) (hab : a ≤ b) :=
    h.sub_restrict_dist_le_integral hbot hlsc ha.1 hab
  exact ⟨absolutelyContinuousOnInterval_of_integral_bound hT
      (h.sub_restrict_intervalIntegrable_metricSpeed hbot hlsc le_rfl hT) hupper,
    (h.sub_restrict_action hbot hlsc le_rfl hT).1, hupper⟩

/-- Every locally integrable distance control dominates the metric speed almost everywhere
in positive time. -/
theorem sub_restrict_metricSpeed_minimal (h : IsBaseSolution φ C κ u) (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {m : ℝ → ℝ}
    (hi : ∀ a b : ℝ, 0 < a → a < b → IntervalIntegrable m volume a b)
    (hd : ∀ a b : ℝ, 0 < a → a ≤ b → dist (u a) (u b) ≤ ∫ r in a..b, m r) :
    ∀ᵐ t : ℝ, 0 < t → metricSpeed u t ≤ m t :=
  ae_metricSpeed_le_of_upperGradient (h.lipschitzOnPositiveIntervals hbot hlsc) hi hd

end EVIPaper.Sec8.IsBaseSolution
