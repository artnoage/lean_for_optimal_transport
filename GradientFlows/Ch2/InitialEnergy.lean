module

/- Written by codex. -/

public import GradientFlows.Ch2.StrongLimits

/-!
# Initial energy of a generalized minimizing movement

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Definition 2.0.6, p. 42,
and Theorem 2.3.3, pp. 46–47. Equality of the initial energies suffices for the
pointwise convergence of energies (2.3.6) and the energy identity (2.3.9).
-/

@[expose] public section

namespace GradientFlows

open Filter MeasureTheory Set Topology EVIPaper.Sec2
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

private theorem bounded_dist_from {v : ℕ → X} {x : X} (h : ∃ C : ℝ, ∀ n, dist (v n) x ≤ C)
    (y : X) : ∃ C : ℝ, ∀ n, dist (v n) y ≤ C := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C + dist x y, fun n ↦ (dist_triangle _ x y).trans (add_le_add_left (hC n) _)⟩

/-- In the definition of a GMM, the initial datum may be replaced by any point of
the same energy. The same partitions and discrete solutions witness the result. -/
theorem IsGMM.congr_initial_energy {σ : TopologicalSpace X} {φ : X → EReal} {p : ℝ}
    {x y : X} {u : ℝ → X} (hu : IsGMM σ φ p x u) (hxy : φ y = φ x) : IsGMM σ φ p y u := by
  obtain ⟨P, U, hmesh, hU, hE, hC, hlim⟩ := hu
  exact ⟨P, U, hmesh, hU, hxy ▸ hE, bounded_dist_from hC y, hlim⟩

/-- **AGS Theorem 2.3.3, identity (2.3.9)**. If the time-zero value of a GMM has the
energy of the prescribed initial datum, the curve has maximal slope for the relaxed slope
and satisfies the exact energy identity with that initial energy. -/
theorem IsGMM.isCurveOfMaximalSlope_of_initial_energy {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    (hu : IsGMM σ φ p u₀ u) (hE : φ (u 0) = φ u₀)
    (hg : IsStrongUpperGradient φ fun x ↦ (relaxedSlope σ φ x).toENNReal) :
    IsCurveOfMaximalSlope p φ (fun x ↦ (relaxedSlope σ φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  have hdom : u 0 ∈ dom φ := mem_dom.mpr (hE.trans_lt (mem_dom.mp hu₀))
  obtain ⟨hmax, hid⟩ := IsGMM.isCurveOfMaximalSlope hσ hp hls hco hc hdom
    (hu.congr_initial_energy hE) rfl hg
  exact ⟨hmax, fun t ht ↦ ⟨(hid t ht).1, (hid t ht).2.trans hE⟩⟩

/-- **AGS Theorem 2.3.3, limit (2.3.6)**. If the limiting curve starts at the
prescribed energy, the energies of the given discrete interpolants converge at every
nonnegative time along the full approximating sequence. -/
theorem tendsto_energy_of_seq_of_initial_energy {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hen : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)))
    (hC : ∃ C : ℝ, ∀ n, dist (U n 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t)))
    (hE : φ (u 0) = φ u₀) (hg : IsStrongUpperGradient φ fun x ↦ (relaxedSlope σ φ x).toENNReal) :
    ∀ t, 0 ≤ t → Tendsto (fun n ↦ φ ((P n).interp (U n) t)) atTop (𝓝 (φ (u t))) := by
  have hdom : u 0 ∈ dom φ := mem_dom.mpr (hE.trans_lt (mem_dom.mp hu₀))
  exact tendsto_energy_of_seq hσ hp hls hco hc hdom hmesh hU (hE ▸ hen) (bounded_dist_from hC _)
    hconv rfl hg

/-- **AGS Theorem 2.3.3, (2.3.7)–(2.3.8)**. Matching the energy of the actual initial point
gives strong convergence of the discrete speeds and right-node slopes along the given sequence. -/
theorem tendsto_integral_speed_and_slope_of_seq_of_initial_energy {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hen : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)))
    (hC : ∃ C : ℝ, ∀ n, dist (U n 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t)))
    (hE : φ (u 0) = φ u₀) (hg : IsStrongUpperGradient φ fun x ↦ (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ ∫ t in Ioc 0 T, |(P n).speed (U n) t - (metricDeriv u t).toReal| ^ p)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ t in Ioc 0 T, |(metricSlope φ ((P n).interp (U n) t)).toReal -
        (relaxedSlope σ φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0) := by
  rcases hT.eq_or_lt with rfl | hT
  · simp
  have hdom : u 0 ∈ dom φ := mem_dom.mpr (hE.trans_lt (mem_dom.mp hu₀))
  exact tendsto_integral_speed_and_slope_of_seq hσ hp hls hco hc hdom hmesh hU (hE ▸ hen)
    (bounded_dist_from hC _) hconv rfl hg hT

private theorem memLp_interp_Icc {Y : Type*} [NormedAddCommGroup Y]
    (P : Partition) (v : ℕ → Y) (r : ℝ≥0∞) (T : ℝ) :
    MemLp (P.interp v) r (volume.restrict (Icc 0 T)) := by
  let : IsFiniteMeasure (volume.restrict (Icc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Icc_lt_top⟩
  have hm : StronglyMeasurable v := StronglyMeasurable.of_discrete
  apply MemLp.of_bound (hm.comp_measurable P.measurable_index).aestronglyMeasurable
    (∑ i ∈ Finset.range (P.index T + 1), ‖v i‖)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact Finset.single_le_sum (f := fun i ↦ ‖v i‖) (fun i _ ↦ norm_nonneg _) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (P.index_le_of_le_t (ht.2.trans (P.le_t_index T)))))

private theorem tendsto_eLpNorm_of_integral_rpow {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {r : ℝ}
    (hr : 0 < r) (hf : ∀ n, MemLp (f n) (ENNReal.ofReal r) μ)
    (hl : Tendsto (fun n ↦ ∫ t, |f n t| ^ r ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ eLpNorm (f n) (ENNReal.ofReal r) μ) atTop (𝓝 0) := by
  simp_rw [MemLp.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top (hf _), ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs]
  have h := (ENNReal.continuous_ofReal.tendsto _).comp (hl.rpow_const (Or.inr (inv_nonneg.mpr hr.le)))
  simpa only [Function.comp_def, Real.zero_rpow (inv_ne_zero hr.ne'), ENNReal.ofReal_zero] using h

/-- **AGS (2.3.7)–(2.3.8) in local `Lᵖ` norms**. On each closed time interval `[0,T]`, the
speed error tends to zero in `Lᵖ` and the node-slope error in the conjugate `Lᵠ`. -/
theorem tendsto_eLpNorm_speed_and_slope_of_seq_of_initial_energy {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]
    (hp : 1 < p) (hls : SeqLSCOnBounded σ φ) (hco : IsCoercive φ p)
    (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X}
    {P : ℕ → Partition} {U : ℕ → ℕ → X} (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hen : Tendsto (fun n ↦ φ (U n 0)) atTop (𝓝 (φ u₀)))
    (hC : ∃ C : ℝ, ∀ n, dist (U n 0) u₀ ≤ C)
    (hconv : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t)))
    (hE : φ (u 0) = φ u₀) (hg : IsStrongUpperGradient φ fun x ↦ (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun n ↦ eLpNorm (fun t ↦ (P n).speed (U n) t - (metricDeriv u t).toReal)
      (ENNReal.ofReal p) (volume.restrict (Icc 0 T))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ (metricSlope φ ((P n).interp (U n) t)).toReal -
        (relaxedSlope σ φ (u t)).toReal) (ENNReal.ofReal p.conjExponent)
        (volume.restrict (Icc 0 T))) atTop (𝓝 0) := by
  obtain ⟨hv, hs⟩ := tendsto_integral_speed_and_slope_of_seq_of_initial_energy hσ hp hls hco hc
    hu₀ hmesh hU hen hC hconv hE hg hT
  have hdom : u 0 ∈ dom φ := mem_dom.mpr (hE.trans_lt (mem_dom.mp hu₀))
  obtain ⟨k, V, e, A, τs, us, m, hk, hset, h0, _, hL⟩ := exists_discreteSolutionLimit_of_seq
    hσ hp hls hco hc hdom hmesh hU (hE ▸ hen) (bounded_dist_from hC _) hconv rfl
  have hpq := Real.HolderConjugate.conjExponent hp
  have hmd := (hL.ac T).memLp_metricDeriv ordConnected_Icc Fact.out
  have hmax := (hL.isCurveOfMaximalSlope hset (hmesh.comp hk.tendsto_atTop)
    (fun n ↦ hU (k n)) h0 hdom hg).1
  obtain ⟨_, _, _, heq⟩ := hmax.ae_eq isOpen_Ioi ordConnected_Ioi hp (hg.isWeakUpperGradient hset.nb)
  have hq : p * p.conjExponent⁻¹ = p - 1 := by
    rw [Real.conjExponent, inv_div]; field_simp [hpq.pos.ne']
  have hgLp : MemLp (fun t ↦ (relaxedSlope σ φ (u t)).toReal)
      (ENNReal.ofReal p.conjExponent) (volume.restrict (Icc 0 T)) := by
    have hpow := hmd.norm_rpow_div (ENNReal.ofReal (p - 1))
    have hsub := sub_pos.mpr hp
    rw [← ENNReal.ofReal_div_of_pos hsub, ENNReal.toReal_ofReal hsub.le] at hpow
    rw [← restrict_Ioc_eq_restrict_Icc] at hpow ⊢
    apply (memLp_congr_ae ?_).mp hpow
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae heq] with t ht he
    have h := congrArg ENNReal.toReal (he ht.1).1
    simp only [← ENNReal.toReal_rpow, EReal.toReal_toENNReal (relaxedSlope_nonneg σ φ (u t))] at h
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg, ← hq, Real.rpow_mul ENNReal.toReal_nonneg, h,
      Real.rpow_rpow_inv (EReal.toReal_nonneg (relaxedSlope_nonneg σ φ (u t))) hpq.symm.pos.ne']
  refine ⟨tendsto_eLpNorm_of_integral_rpow hpq.pos (fun n ↦ ((P n).memLp_speed (U n) hpq.pos T).sub
    hmd) ?_, tendsto_eLpNorm_of_integral_rpow hpq.symm.pos (fun n ↦ (memLp_interp_Icc (P n)
    (fun i ↦ (metricSlope φ (U n i)).toReal) _ T).sub hgLp) ?_⟩
  · simpa only [integral_Icc_eq_integral_Ioc] using hv
  · simpa only [integral_Icc_eq_integral_Ioc] using hs

end GradientFlows
