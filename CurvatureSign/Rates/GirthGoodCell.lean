module

public import CurvatureSign.Rates.GirthSpeed

/-!
# Integrated comparison on a good cell

Splitting the EVI at each interior time and integrating over that time
cancels the full flow-energy integral. Only node distances enter the
result, so the estimate can be summed directly over a run of good cells.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology MeasureTheory EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped Interval

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {ell h : ℝ} {U : ℕ → X} {u : ℝ → X}

/-- At every time strictly inside this cell there is an admissible chord
from the new node to the flow observer with nonpositive arrival defect. -/
def GoodCell (φ : X → EReal) (ell h : ℝ) (U : ℕ → X) (u : ℝ → X) (j : ℕ) : Prop :=
  ∀ t ∈ Ioo ((j : ℝ)*h) (((j+1 : ℕ) : ℝ)*h), ∃ γ : ℝ → X,
    IsGeodesicBetween γ (U (j+1)) (u t) ∧ EndpointInequality φ (-ell) γ ∧
      ordinaryDefect (U j) γ ≤ 0

namespace ExactFlowComparison

theorem energy_intervalIntegrable (P : ExactFlowComparison φ ell h U u) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable (fun t ↦ (φ (u t)).toReal) volume a b := by
  apply AntitoneOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact P.flow_energy_antitone.mono (fun _ hx ↦ ha.trans hx.1)

/-- The integrated EVI extends to intervals whose left endpoint is zero
when the initial energy is finite and the trajectory starts there. -/
theorem evi_on_closed_time (P : ExactFlowComparison φ ell h U u) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) {w : X} (hw : w ∈ dom φ) :
    EVIInequality φ (-ell) u w a b := by
  rcases ha.eq_or_lt with hz | hp
  · subst a
    let f := fun t ↦ (φ (u t)).toReal + (-ell)/2*dist (u t) w^2
    have hc := (P.flow.continuousOn_Ici P.starts).mono (show Icc 0 b ⊆ Ici 0 from Icc_subset_Ici_self)
    have hdist : ContinuousOn (fun t ↦ (-ell)/2*dist (u t) w^2) (Icc 0 b) :=
      continuousOn_const.mul ((continuousOn_dist hc continuousOn_const).pow 2)
    have hi := (P.energy_intervalIntegrable le_rfl hab.le).add (hdist.intervalIntegrable_of_Icc hab.le)
    have hint : IntegrableOn f (uIcc 0 b) := by
      rw [uIcc_of_le hab.le]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mp hi
    have hprim := intervalIntegral.continuousOn_primitive_interval_left hint
    rw [uIcc_of_le hab.le] at hprim
    have hmem : Icc (0:ℝ) b ∈ 𝓝[>] 0 :=
      mem_of_superset (Ioo_mem_nhdsGT hab) Ioo_subset_Icc_self
    have hl := (hprim 0 (left_mem_Icc.mpr hab.le)).tendsto.mono_left (nhdsWithin_le_of_mem hmem)
    have hdist0 := (P.starts.dist (tendsto_const_nhds (x := w))).pow 2
    have hleft := ((tendsto_const_nhds (x := (1/2:ℝ)*dist (u b) w^2)).sub
      (hdist0.const_mul (1/2:ℝ))).add hl
    have hr : Tendsto (fun s : ℝ ↦ (b-s)*(φ w).toReal) (𝓝[>] 0) (𝓝 ((b-0)*(φ w).toReal)) :=
      (show Continuous (fun s : ℝ ↦ (b-s)*(φ w).toReal) by fun_prop).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto hleft hr
    filter_upwards [Ioo_mem_nhdsGT hab] with t ht
    exact P.flow.evi w hw t b ht.1 ht.2
  · exact P.flow.evi w hw a b hp hab

private theorem observer_integral_bound (P : ExactFlowComparison φ ell h U u) {w : X}
    (hw : w ∈ dom φ) {a b D : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hD : ∀ t ∈ Icc a b, dist (u t) w ≤ D) :
    Fsq w (u b) - Fsq w (u a) + (∫ t in a..b, (φ (u t)).toReal) ≤
      (b-a)*((φ w).toReal + ell*D^2/2) := by
  have E := P.evi_on_closed_time ha hab hw
  have hc := (P.flow.continuousOn_Ici P.starts).mono (show Icc a b ⊆ Ici 0 from fun _ ht ↦ ha.trans ht.1)
  have hcD : ContinuousOn (fun s ↦ (-ell)/2*dist (u s) w^2) (Icc a b) :=
    continuousOn_const.mul ((continuousOn_dist hc continuousOn_const).pow 2)
  have hi := hcD.intervalIntegrable_of_Icc (μ := volume) hab.le
  rw [EVIInequality, intervalIntegral.integral_add (P.energy_intervalIntegrable ha hab.le) hi] at E
  have he := P.ell_nonneg
  have hD0 := dist_nonneg.trans (hD a (left_mem_Icc.mpr hab.le))
  have H := intervalIntegral.integral_mono_on (μ := volume) hab.le
    (f := fun _ ↦ (-ell)/2*D^2) intervalIntegrable_const hi (fun x hx ↦
      mul_le_mul_of_nonpos_left ((sq_le_sq₀ dist_nonneg hD0).mpr (hD x hx)) (by linarith))
  rw [intervalIntegral.integral_const, smul_eq_mul] at H
  unfold Fsq
  linarith only [E, H]

/-- Comparison on one good cell. Splitting the EVI at every possible
time yields the half energy drop and the full squared-step cancellation. -/
theorem good_cell_increment (P : ExactFlowComparison φ ell h U u) {j : ℕ}
    (hg : GoodCell φ ell h U u j) {D : ℝ}
    (hD : ∀ t ∈ Icc ((j : ℝ)*h) (((j+1 : ℕ) : ℝ)*h),
      dist (u t) (U j) ≤ D ∧ dist (u t) (U (j+1)) ≤ D) :
    Fsq (U (j+1)) (u (((j+1 : ℕ) : ℝ)*h)) - Fsq (U j) (u ((j : ℝ)*h)) ≤
      (h*((φ (U j)).toReal - (φ (U (j+1))).toReal) - dist (U j) (U (j+1))^2)/2 + ell*h*D^2 := by
  let a := (j : ℝ)*h
  let b := ((j+1 : ℕ) : ℝ)*h
  let A := Fsq (U (j+1)) (u b) - Fsq (U j) (u a)
  let q := (φ (U j)).toReal - (φ (U (j+1))).toReal
  let c := dist (U j) (U (j+1))^2/2
  let E := fun t ↦ (φ (u t)).toReal
  have hh := P.step_pos
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : b = a+h := by dsimp [a,b]; rw [Nat.cast_succ]; ring
  have hab : a < b := by linarith
  have hE := P.energy_intervalIntegrable ha hab.le
  let K := (∫ r in a..b, E r) + c - ell*h*D^2
  have H (t : ℝ) (ht : t ∈ Ioo a b) : A + K ≤ (t-a)*q + h*E t := by
    obtain ⟨γ, hγ, hadm, hsign⟩ := hg t ht
    have hD0 := dist_nonneg.trans (hD t (Ioo_subset_Icc_self ht)).2
    have he := P.ell_nonneg
    have hd := (sq_le_sq₀ dist_nonneg hD0).mpr (hD t (Ioo_subset_Icc_self ht)).2
    have hdisc := arrival_of_nonpositive_defect P.neverBot hh (P.mem_node (j+1))
      (P.mem_flow (ha.trans ht.1.le)) (P.scheme.step j) hγ hadm hsign
    have hleft := P.observer_integral_bound (P.mem_node j) ha ht.1
      (D := D) (fun x hx ↦ (hD x ⟨hx.1, hx.2.trans ht.2.le⟩).1)
    have hright := P.observer_integral_bound (P.mem_node (j+1)) (ha.trans ht.1.le) ht.2
      (D := D) (fun x hx ↦ (hD x ⟨ht.1.le.trans hx.1, hx.2⟩).2)
    have hsum := intervalIntegral.integral_add_adjacent_intervals
      (P.energy_intervalIntegrable ha ht.1.le) (P.energy_intervalIntegrable (ha.trans ht.1.le) ht.2.le)
    dsimp only [A, K, c, E, q]
    unfold Fsq at hdisc hleft hright ⊢
    rw [dist_comm (U j) (u t), dist_comm (U (j+1)) (u t)] at hdisc
    rw [hb] at hright hsum ⊢
    nlinarith only [hdisc, hleft, hright, hsum, mul_le_mul_of_nonneg_left hd (mul_nonneg he hh.le)]
  have hlin : IntervalIntegrable (fun t : ℝ ↦ (t-a)*q) volume a b :=
    (show Continuous (fun t : ℝ ↦ (t-a)*q) by fun_prop).intervalIntegrable a b
  have havg := intervalIntegral.integral_mono_on_of_le_Ioo hab.le (μ := volume)
    (f := fun _ ↦ A+K) intervalIntegrable_const (hlin.add (hE.const_mul h)) H
  have hpoly : (∫ t in a..b, (t-a)*q) = h^2*q/2 := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub
      (f := fun t : ℝ ↦ t) (g := fun _ ↦ a) (continuous_id.intervalIntegrable a b)
      intervalIntegrable_const, integral_id,
      intervalIntegral.integral_const, smul_eq_mul, hb]
    ring
  rw [intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_add hlin
    (hE.const_mul h), hpoly, intervalIntegral.integral_const_mul, hb, add_sub_cancel_left] at havg
  change A ≤ (h*q - dist (U j) (U (j+1))^2)/2 + ell*h*D^2
  apply le_of_mul_le_mul_left _ hh
  dsimp only [K,c] at havg
  rw [← hb] at havg
  linarith only [havg]

end ExactFlowComparison
end CurvatureSign
