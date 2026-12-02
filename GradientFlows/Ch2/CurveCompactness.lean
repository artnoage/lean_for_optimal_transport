module

/- Written by codex. -/

public import GradientFlows.Ch2.SpeedIntegral
public import GradientFlows.Ch2.WeakLpCompactness

/-!
# Metric compactness from local weak convergence of the discrete speeds

The curve and metric derivative conclusions of AGS Corollary 3.3.4 (2008), pp. 70–71.
-/

@[expose] public section

namespace GradientFlows

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

variable {X : Type*} [m : MetricSpace X] {σ : TopologicalSpace X}

/-- A weak limit of nonnegative discrete speeds bounds all distances of a subsequential
pointwise limit of the step interpolants. On every finite time interval the limit is `AC^p`
and its metric derivative is bounded almost everywhere by the same speed. -/
theorem exists_curve_of_weak_speed {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hσ : IsCompatibleTopology σ) {P : ℕ → Partition} {U : ℕ → ℕ → X} {A : ℝ → ℝ}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hweak : TendstoWeakLpLoc p (fun n ↦ (P n).speed (U n)) A) (hnn : ∀ t, 0 ≤ A t)
    (hK : ∀ t, 0 ≤ t → ∀ k : ℕ → ℕ, StrictMono k → ∃ x, ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun n ↦ (P (k (j n))).interp (U (k (j n))) t) atTop (@nhds X σ x)) :
    ∃ (k : ℕ → ℕ) (u : ℝ → X), StrictMono k ∧
      (∀ t, 0 ≤ t → Tendsto (fun n ↦ (P (k n)).interp (U (k n)) t) atTop (@nhds X σ (u t))) ∧
      (∀ ⦃s t⦄, 0 ≤ s → s ≤ t → dist (u s) (u t) ≤ ∫ r in s..t, A r) ∧
      (∀ T, IsACp p u (Icc 0 T)) ∧ ∀ᵐ t, 0 ≤ t → metricDeriv u t ≤ ENNReal.ofReal (A t) := by
  let : TopologicalSpace X := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let F (t : ℝ) := ∫ r in (0:ℝ)..t, A r
  have hInt (T : ℝ) (hT : 0 ≤ T) : IntervalIntegrable A volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact (hweak.limit_memLp T).integrable hp.out
  have hF (t : Ici (0:ℝ)) : ContinuousAt (fun s : Ici (0:ℝ) ↦ F s) t := by
    have htn : 0 ≤ (t:ℝ) := t.property
    have H : 0 ≤ (t:ℝ) + 1 := by linarith
    have hb : (t:ℝ) ∈ uIcc 0 ((t:ℝ)+1) := by rw [uIcc_of_le H]; exact ⟨t.property, by linarith⟩
    have hc := intervalIntegral.continuousOn_primitive_interval' (hInt _ H) left_mem_uIcc _ hb
    apply hc.tendsto.comp
    refine tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.continuousAt, ?_⟩
    have hlt : (t:ℝ) < (t:ℝ)+1 := by linarith
    filter_upwards [continuous_subtype_val.continuousAt.eventually_lt_const hlt] with s hs
    rw [uIcc_of_le H]; exact ⟨s.property, hs.le⟩
  have heq (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) : (∫ r in s..t, A r) = dist (F s) (F t) := by
    have hi := intervalIntegral.integral_nonneg (μ := volume) hst (fun x _ ↦ hnn x)
    have hd := intervalIntegral.integral_interval_sub_left (hInt t (hs.trans hst)) (hInt s hs)
    change F t - F s = _ at hd
    rw [dist_comm, Real.dist_eq, hd, abs_of_nonneg hi]
  let W (s t : Ici (0:ℝ)) := edist (F (s:ℝ)) (F (t:ℝ))
  let v (n : ℕ) (s : Ici (0:ℝ)) := (P n).interp (U n) s
  have hle (s t : Ici (0:ℝ)) (hst : s ≤ t) : limsup (fun n ↦ edist (v n s) (v n t)) atTop ≤ W s t := by
    have hb := limsup_edist_interp_le_integral hmesh hInt
      (fun _ _ hs hst ↦ hweak.tendsto_intervalIntegral hs hst) s.property hst
    simpa only [v, W, heq _ _ s.property hst, ← edist_dist] using hb
  have hpair (s t : Ici (0:ℝ)) : limsup (fun n ↦ edist (v n s) (v n t)) atTop ≤ W s t := by
    rcases le_total s t with h | h
    · exact hle s t h
    · simpa only [W, edist_comm (F (t:ℝ)), edist_comm (v _ t)] using hle t s h
  obtain ⟨k, z, hk, _, hz, hd, _⟩ := refinedAscoli_of_pointwise hσ v (K := fun _ ↦ univ) (by
    intro t k hk
    obtain ⟨x, j, hj, hx⟩ := hK t t.property k hk
    exact ⟨x, mem_univ _, j, hj, hx⟩) hpair countable_empty (by
      intro t _
      have h := (hF t).tendsto.edist (tendsto_const_nhds (x := F t))
      simpa only [W, edist_self] using h.mono_left (nhdsWithin_le_nhds (s := {t}ᶜ)))
  let u (t : ℝ) := z ⟨max t 0, le_max_right _ _⟩
  have hu {t : ℝ} (ht : 0 ≤ t) : u t = z ⟨t, ht⟩ := congrArg z (Subtype.ext (max_eq_left ht))
  have hdist {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : dist (u s) (u t) ≤ ∫ r in s..t, A r := by
    have h := hd ⟨s, hs⟩ ⟨t, hs.trans hst⟩
    rw [hu hs, hu (hs.trans hst), heq s t hs hst]
    simpa only [W, edist_dist, ENNReal.ofReal_le_ofReal_iff dist_nonneg] using h
  refine ⟨k, u, hk, fun t ht ↦ (hu ht).symm ▸ hz ⟨t, ht⟩, @hdist,
    fun T ↦ ⟨A, hweak.limit_memLp T, by intro s hs t _ hst; exact hdist hs.1 hst⟩, ?_⟩
  have hb (n : ℕ) := metricDeriv_le_ofReal_of_memLp (v := u) ordConnected_Icc hp.out
    (hweak.limit_memLp n) (by intro s hs t _ hst; exact hdist hs.1 hst)
  filter_upwards [ae_all_iff.2 hb] with t ht ht0
  obtain ⟨n, hn⟩ := exists_nat_ge t
  exact ht n ⟨ht0, hn⟩

end GradientFlows
