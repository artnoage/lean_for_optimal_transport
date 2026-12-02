module

/- Written by codex. -/

public import GradientFlows.Ch2.APriori
public import GradientFlows.Ch2.RefinedAscoli

/-!
# Distance estimates from the integrals of the discrete speeds

Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Corollary 3.3.4,
equations (3.3.12)–(3.3.13), p. 71. Positivity allows the rounded upper endpoint to be
bounded first by a fixed larger time, then brought back to the original time in the limit.
-/

@[expose] public section

namespace GradientFlows

open Filter MeasureTheory Set Topology
open scoped ENNReal Interval

variable {X : Type*} [MetricSpace X]

/-- Rounding a nonnegative time up to a node increases it by at most one mesh. -/
theorem Partition.t_index_le_add_mesh (P : Partition) {t : ℝ} (ht : 0 ≤ t) :
    P.t (P.index t) ≤ t + P.mesh := by
  cases hidx : P.index t with
  | zero => simpa using add_nonneg ht P.mesh_pos.le
  | succ n =>
    have hb := ((P.index_eq_iff (Nat.succ_pos n)).mp hidx).1
    rw [P.t_succ]
    exact add_le_add (by simpa using hb.le) (P.step_le_mesh n)

/-- The length accumulated on one whole cell is the step distance. -/
theorem Partition.integral_speed_step (P : Partition) (U : ℕ → X) (n : ℕ) :
    IntervalIntegrable (P.speed U) volume (P.t n) (P.t (n+1)) ∧
      (∫ t in P.t n..P.t (n+1), P.speed U t) = dist (U (n+1)) (U n) := by
  have hab := (P.t_strictMono (Nat.lt_succ_self n)).le
  let c := dist (U (n+1)) (U n) / P.step n
  have heq : EqOn (P.speed U) (fun _ ↦ c) (Ioc (P.t n) (P.t (n+1))) :=
    fun _ ht ↦ P.speed_of_mem_Ioc U ht
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrableOn_const (C := c) measure_Ioc_lt_top.ne).congr_fun heq.symm measurableSet_Ioc
  · rw [intervalIntegral.integral_congr_ae (g := fun _ ↦ c)
      (Eventually.of_forall fun t ht ↦ heq (by rwa [uIoc_of_le hab] at ht)),
      intervalIntegral.integral_const, P.t_succ, smul_eq_mul, add_sub_cancel_left]
    dsimp [c]
    field_simp [(P.step_pos n).ne']

/-- The distance between two nodes is bounded by the integral of the discrete speed. -/
theorem Partition.dist_le_integral_speed_nodes (P : Partition) (U : ℕ → X) {i j : ℕ} (hij : i ≤ j) :
    IntervalIntegrable (P.speed U) volume (P.t i) (P.t j) ∧
      dist (U i) (U j) ≤ ∫ t in P.t i..P.t j, P.speed U t := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    obtain ⟨hint, hdist⟩ := P.integral_speed_step U j
    refine ⟨ih.1.trans hint, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hint, hdist, dist_comm (U (j+1))]
    exact (dist_triangle _ (U j) _).trans (add_le_add ih.2 le_rfl)

/-- The integral on a fixed interval starting at `s` bounds the displacement as soon as its
right endpoint covers the node containing `t`. -/
theorem Partition.dist_interp_le_integral_speed (P : Partition) (U : ℕ → X) {s t b : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hb : t + P.mesh ≤ b) :
    dist (P.interp U s) (P.interp U t) ≤ ∫ r in s..b, P.speed U r := by
  have hidx := P.index_le_of_le_t (hst.trans (P.le_t_index t))
  have hsB : s ≤ b := (hst.trans (le_add_of_nonneg_right P.mesh_pos.le)).trans hb
  have hint : IntervalIntegrable (P.speed U) volume s b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsB]
    have h0 := (P.dist_le_integral_speed_nodes U (Nat.zero_le (P.index b))).1.1
    exact h0.mono_set (Ioc_subset_Ioc (by simpa using hs) (P.le_t_index b))
  refine (P.dist_le_integral_speed_nodes U hidx).2.trans <|
    intervalIntegral.integral_mono_interval (P.le_t_index s) (P.t_strictMono.monotone hidx)
      ((P.t_index_le_add_mesh (hs.trans hst)).trans hb) (.of_forall fun r ↦ ?_) hint
  dsimp [Partition.speed]
  split
  · exact le_rfl
  · exact div_nonneg dist_nonneg (P.step_pos _).le

/-- **AGS (3.3.13).** Convergence of speed integrals on each fixed interval gives the sharp
asymptotic distance bound, even though the partition cells containing the endpoints vary. -/
theorem limsup_edist_interp_le_integral {P : ℕ → Partition} {U : ℕ → ℕ → X} {A : ℝ → ℝ}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hA : ∀ T, 0 ≤ T → IntervalIntegrable A volume 0 T)
    (hint : ∀ s t, 0 ≤ s → s ≤ t → Tendsto (fun n ↦ ∫ r in s..t, (P n).speed (U n) r)
      atTop (𝓝 (∫ r in s..t, A r))) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    limsup (fun n ↦ edist ((P n).interp (U n) s) ((P n).interp (U n) t)) atTop ≤
      ENNReal.ofReal (∫ r in s..t, A r) := by
  have hpad (b : ℝ) (hb : t < b) :
      limsup (fun n ↦ edist ((P n).interp (U n) s) ((P n).interp (U n) t)) atTop ≤
        ENNReal.ofReal (∫ r in s..b, A r) := by
    have hevent := hmesh.eventually_lt_const (sub_pos.mpr hb)
    have hcomp : ∀ᶠ n in atTop, edist ((P n).interp (U n) s) ((P n).interp (U n) t) ≤
        ENNReal.ofReal (∫ r in s..b, (P n).speed (U n) r) := by
      filter_upwards [hevent] with n hn
      rw [edist_dist]
      exact ENNReal.ofReal_le_ofReal ((P n).dist_interp_le_integral_speed (U n) hs hst (by linarith))
    exact (limsup_le_limsup hcomp).trans_eq ((ENNReal.continuous_ofReal.tendsto _).comp
      (hint s b hs (hst.trans hb.le))).limsup_eq
  have hpos : 0 ≤ t + 1 := by linarith
  have hbox : Ioc t (t+1) ⊆ uIcc 0 (t+1) := by
    rw [uIcc_of_le hpos]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (hs.trans hst))
  have hne : t < t+1 := by linarith
  have : (𝓝[Ioc t (t+1)] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioc hne.ne]; exact left_mem_Icc.mpr hne.le)
  have hsbox : s ∈ uIcc 0 (t+1) := by rw [uIcc_of_le hpos]; exact ⟨hs, hst.trans hne.le⟩
  have htbox : t ∈ uIcc 0 (t+1) := by rw [uIcc_of_le hpos]; exact ⟨hs.trans hst, hne.le⟩
  have hc := (intervalIntegral.continuousOn_primitive_interval' (hA _ hpos) hsbox t htbox).mono hbox
  exact ge_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hc)
    ((show ∀ᶠ b in 𝓝[Ioc t (t+1)] t, b ∈ Ioc t (t+1) from self_mem_nhdsWithin).mono
      fun b hb ↦ hpad b hb.1)

end GradientFlows
