module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import Mathlib

/-!
# AGS Proposition 5.1.8 and Corollary 5.1.9: supports and Dirac masses

Formalises `AGS-5.1.8` (p. 112). The support (5.0.1) is Mathlib's `MeasureTheory.Measure.support`.

## Main theorems
* `GradientFlows.exists_tendsto_mem_support` — Proposition 5.1.8, (5.1.25): if `μₙ → μ` narrowly,
  every point of `supp μ` is the limit of points `xₙ ∈ supp μₙ`.
* `GradientFlows.tendsto_diracProba_iff` — Corollary 5.1.9, first part (Mathlib).
* `GradientFlows.exists_eq_diracProba_of_tendsto` — Corollary 5.1.9, second part: a narrow limit of
  Dirac masses `δ_{xₙ}` is a Dirac mass `δ_x`, and `xₙ → x`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

namespace GradientFlows

variable {X : Type*} [PseudoMetricSpace X] [HereditarilyLindelofSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X]

/-- **Proposition 5.1.8**, (5.1.25): if `μₙ → μ` narrowly and `x ∈ supp μ`, then there are
`xₙ ∈ supp μₙ` with `xₙ → x`, i.e. `supp μ ⊂ K-liminf supp μₙ`. -/
theorem exists_tendsto_mem_support {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto μs atTop (𝓝 μ)) {x : X} (hx : x ∈ (μ : Measure X).support) :
    ∃ xs : ℕ → X, (∀ n, xs n ∈ (μs n : Measure X).support) ∧ Tendsto xs atTop (𝓝 x) := by
  classical
  set r : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) with hr
  have hrpos : ∀ k, 0 < r k := fun k ↦ by positivity
  have hball : ∀ k, ∀ᶠ n in atTop, (ball x (r k) ∩ (μs n : Measure X).support).Nonempty := by
    intro k
    have hpos : 0 < (μ : Measure X) (ball x (r k)) :=
      (Measure.mem_support_iff_forall x).1 hx _ (ball_mem_nhds x (hrpos k))
    have := eventually_lt_of_lt_liminf (lt_of_lt_of_le hpos
      (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ isOpen_ball))
    filter_upwards [this] with n hn
    exact Measure.nonempty_inter_support_of_pos hn
  choose N hN using fun k ↦ eventually_atTop.1 (hball k)
  set mn : ℕ → ℕ := fun n ↦ Nat.findGreatest (fun m ↦ N m ≤ n) n with hmn
  have hpt : ∀ n, ∃ y ∈ (μs n : Measure X).support, N 0 ≤ n → y ∈ ball x (r (mn n)) := by
    intro n
    by_cases h0 : N 0 ≤ n
    · have hP : N (mn n) ≤ n := Nat.findGreatest_spec (P := fun m ↦ N m ≤ n) (Nat.zero_le n) h0
      obtain ⟨y, hyB, hyS⟩ := hN (mn n) n hP
      exact ⟨y, hyS, fun _ ↦ hyB⟩
    · obtain ⟨y, hy⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (μs n : Measure X))
      exact ⟨y, hy, fun h ↦ absurd h h0⟩
  choose xs hxs hxB using hpt
  refine ⟨xs, hxs, Metric.tendsto_atTop.2 fun δ hδ ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ
  refine ⟨max (max (N 0) (N M)) M, fun n hn ↦ ?_⟩
  have h0 : N 0 ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have hNM : N M ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have hMn : M ≤ n := le_trans (le_max_right _ _) hn
  have hge : M ≤ mn n := Nat.le_findGreatest (P := fun m ↦ N m ≤ n) hMn hNM
  calc dist (xs n) x < r (mn n) := mem_ball.1 (hxB n h0)
    _ ≤ 1 / ((M : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hge 1)
    _ < δ := hM

omit [HereditarilyLindelofSpace X] in
/-- The support of a Dirac mass consists of points at distance `0` from the atom. -/
theorem dist_eq_zero_of_mem_support_dirac {y z : X} (hz : z ∈ (Measure.dirac y).support) :
    dist y z = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) dist_nonneg
  have hpos := (Measure.mem_support_iff_forall z).1 hz _ (ball_mem_nhds z hδ)
  rw [Measure.dirac_apply' _ measurableSet_ball] at hpos
  have hy : y ∈ ball z δ := by
    by_contra h
    simp [indicator_of_notMem h] at hpos
  rw [zero_add]
  exact (mem_ball.1 hy).le

omit [HereditarilyLindelofSpace X] in
/-- **Corollary 5.1.9**, first part: `xₙ → x` iff `δ_{xₙ} → δ_x` narrowly. -/
theorem tendsto_diracProba_iff {xs : ℕ → X} {x : X} :
    Tendsto (fun n ↦ diracProba (xs n)) atTop (𝓝 (diracProba x)) ↔ Tendsto xs atTop (𝓝 x) := by
  have := tendsto_diracProba_iff_tendsto (x := x) (Filter.map xs atTop)
  rwa [tendsto_map'_iff, tendsto_map'_iff] at this

/-- **Corollary 5.1.9**, second part: if `δ_{xₙ}` converges narrowly to some `μ`, then `μ = δ_x`
for a point `x` with `xₙ → x`. -/
theorem exists_eq_diracProba_of_tendsto [BorelSpace X] {xs : ℕ → X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun n ↦ diracProba (xs n)) atTop (𝓝 μ)) :
    ∃ x : X, μ = diracProba x ∧ Tendsto xs atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := Measure.nonempty_support (IsProbabilityMeasure.ne_zero (μ : Measure X))
  obtain ⟨ys, hys, hyx⟩ := exists_tendsto_mem_support h hx
  have hxs : Tendsto xs atTop (𝓝 x) := by
    refine Metric.tendsto_atTop.2 fun δ hδ ↦ ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hyx δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h0 : dist (xs n) (ys n) = 0 := dist_eq_zero_of_mem_support_dirac (hys n)
    calc dist (xs n) x ≤ dist (xs n) (ys n) + dist (ys n) x := dist_triangle _ _ _
      _ < δ := by rw [h0, zero_add]; exact hN n hn
  exact ⟨x, tendsto_nhds_unique h (tendsto_diracProba_iff.2 hxs), hxs⟩

end GradientFlows
