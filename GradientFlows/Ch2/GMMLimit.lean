module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 3.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.LimitEnergy
public import GradientFlows.Ch2.WeakLimitCurve

/-!
# AGS (2.3.6): energies converge along the whole GMM sequence

* `GradientFlows.exists_discreteSolutionLimit_of_seq` — a sequence of discrete solutions that
  realises `u ∈ GMM(Φ; u₀)` with `u(0) = u₀` has a subsequence on which the conclusions of
  Corollary 3.3.4 hold with the limit curve `u` itself.
* `GradientFlows.tendsto_energy_of_seq` — **AGS (2.3.6)**: if `|∂⁻φ|` is a strong upper gradient,
  `φ(U_k(t)) → φ(u(t))` for every `t ≥ 0`, along the whole sequence.
* `GradientFlows.IsGMM.isCurveOfMaximalSlope_of_continuity` — **Theorem 2.3.1** for every
  `u ∈ GMM(Φ; u₀)` with `u(0) = u₀`.
* `GradientFlows.exists_isCurveOfMaximalSlope` — existence of curves of maximal slope from every
  `u₀ ∈ D(φ)` (Proposition 2.2.3 with Theorem 2.3.3).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- A sequence realising `u ∈ GMM(Φ; u₀)` with `u(0) = u₀` has a subsequence (`P ∘ k`) carrying
the conclusions of Corollary 3.3.4 with the limit `u` itself. -/
theorem exists_discreteSolutionLimit_of_seq {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t)))
    (hu0 : u 0 = u₀) :
    ∃ (k : ℕ → ℕ) (V : ℕ → ℝ → X) (e A : ℝ → ℝ) (τs : ℝ) (us : X) (m : ℝ),
      StrictMono k ∧ DeGiorgiSetting φ p τs us m ∧ (∀ n, U (k n) 0 ∈ dom φ) ∧
      (∀ n, IsDeGiorgiInterp φ p (P (k n)) (U (k n)) (V n)) ∧
      DiscreteSolutionLimit σ φ p (P ∘ k) (U ∘ k) V u₀ u e A := by
  obtain ⟨C, hC⟩ := hC
  obtain ⟨τs, us, m, -, hs⟩ := exists_deGiorgiSetting_of_lt_tauStar (δ := 0) hσ hls hc hp
    le_rfl (by simpa only [ENNReal.ofReal_zero] using hco.tauStar_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hmesh.eventually_lt_const hs.pos).and
    (hen.eventually (Iio_mem_nhds (mem_dom.1 hu₀))))
  set P' : ℕ → Partition := fun n => P (n + N)
  set U' : ℕ → ℕ → X := fun n => U (n + N)
  have hsh : Tendsto (fun n : ℕ => n + N) atTop atTop := tendsto_add_atTop_nat N
  choose V hV hV0 using fun n => hs.exists_deGiorgiInterp (P' n) (U' n) (hN (n + N) (by omega)).1
  have hint0 : ∀ k, (P k).interp (U k) 0 = U k 0 := fun k => by
    simp [Partition.interp, (P k).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  have hinit : Tendsto (fun n => U' n 0) atTop (@nhds X σ u₀) := by
    have := (hconv 0 le_rfl).comp hsh
    simp only [Function.comp_def, hint0, hu0] at this
    exact this
  obtain ⟨k, u', e, A, hk, hL⟩ := discreteSolution_limit hσ hp hls hco hc hu₀ (hmesh.comp hsh)
    (fun n => hU (n + N)) hV hV0 hinit (hen.comp hsh) ⟨C, Eventually.of_forall fun n => hC _⟩
  have heq : ∀ t, 0 ≤ t → u' t = u t := fun t ht => by
    let := σ
    have := hσ.t2
    exact tendsto_nhds_unique (hL.step_tendsto t ht) ((hconv t ht).comp (hsh.comp hk.tendsto_atTop))
  refine ⟨fun n => k n + N, V ∘ k, e, A, τs, us, m, fun a b hab => by simp [hk hab], hs,
    fun n => mem_dom.2 (hN (k n + N) (by omega)).2, fun n => hV (k n), hL.congr heq⟩

/-- **AGS (2.3.6)**: if `|∂⁻φ|` is a strong upper gradient, then along every sequence of discrete
solutions realising `u ∈ GMM(Φ; u₀)` with `u(0) = u₀`, `φ(U_k(t)) → φ(u(t))` for every `t ≥ 0`. -/
theorem tendsto_energy_of_seq {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t)))
    (hu0 : u 0 = u₀) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal) :
    ∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t))) := by
  obtain ⟨C, hC⟩ := hC
  have hint0 : ∀ k, (P k).interp (U k) 0 = U k 0 := fun k => by
    simp [Partition.interp, (P k).index_eq_zero_iff.mpr (show (0 : ℝ) ≤ 0 from le_rfl)]
  intro t ht
  rcases ht.eq_or_lt with rfl | ht'
  · simpa only [hint0, hu0] using hen
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨k, V, e, A, τs, us, m, hk, hs, h0, hV, hL⟩ := exists_discreteSolutionLimit_of_seq hσ hp
    hls hco hc hu₀ (hmesh.comp hns) (fun j => hU (ns j)) (hen.comp hns)
    ⟨C, fun j => hC (ns j)⟩ (fun t ht => (hconv t ht).comp hns) hu0
  refine ⟨k, ?_⟩
  have hid := ((hL.isCurveOfMaximalSlope hs ((hmesh.comp hns).comp hk.tendsto_atTop)
    (fun j => hU (ns (k j))) h0 hu₀ hg).2 t ht').2.2
  rw [hid]
  exact hL.energy_tendsto t ht

/-- **Existence of curves of maximal slope** (AGS Proposition 2.2.3 with Theorem 2.3.3), every
real `p > 1`: under Assumptions 2.1a–c, if `|∂⁻φ|` is a strong upper gradient, then for every
`u₀ ∈ D(φ)` there is `u ∈ GMM(Φ; u₀)` with `u(0) = u₀`, locally `AC^p`, which is a `p`-curve of
maximal slope for `φ` with respect to `|∂⁻φ|` on `(0, ∞)` and satisfies the energy identity. -/
theorem exists_isCurveOfMaximalSlope {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p) (hc : SeqCompactBoundedSublevels σ φ)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM σ φ p u₀ u ∧ (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      IsCurveOfMaximalSlope p φ (fun x => (relaxedSlope σ φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  obtain ⟨u, hu0, hgmm, hac⟩ := exists_isGMM_of_mem_dom hσ hp hls hco hc hu₀
  obtain ⟨hmax, hid⟩ := hgmm.isCurveOfMaximalSlope hσ hp hls hco hc hu₀ hu0 hg
  exact ⟨u, hu0, hgmm, hac, hmax, hid⟩

/-- **AGS Theorem 2.3.1 for generalized minimizing movements**, every real `p > 1`: under
Assumptions 2.1a–c and the continuity condition (2.3.3), every `u ∈ GMM(Φ; u₀)` with `u₀ ∈ D(φ)`
and `u(0) = u₀` is a `p`-curve of maximal slope for `φ` with respect to `|∂⁻φ|` on `(0, ∞)`. The
weak-upper-gradient hypothesis (2.3.2) is not needed for this conclusion. -/
theorem IsGMM.isCurveOfMaximalSlope_of_continuity {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsGMM σ φ p u₀ u) (hu0 : u 0 = u₀) (hcont : IsContinuousOnSlopeBounded σ φ) :
    IsCurveOfMaximalSlope p φ (fun x => (relaxedSlope σ φ x).toENNReal) u (Ioi 0) := by
  obtain ⟨P, U, hmesh, hU, hen, hC, hconv⟩ := hu
  obtain ⟨k, V, e, A, τs, us, m, hk, hs, h0, hV, hL⟩ :=
    exists_discreteSolutionLimit_of_seq hσ hp hls hco hc hu₀ hmesh hU hen hC hconv hu0
  exact (hL.isCurveOfMaximalSlope_of_continuity hs (hmesh.comp hk.tendsto_atTop)
    (fun n => hU (k n)) hV h0 hcont).1

end GradientFlows
