module

/- Written by codex. -/

public import GradientFlows.Ch2.DiscreteCompactness
import GradientFlows.Ch2.JointContinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Pointwise convergence of the variational interpolants

For Ambrosio, Gigli and Savaré, *Gradient Flows* (2nd ed., 2008), Corollary 3.3.4,
pp. 70–71, mesh refinement makes the discrete and variational interpolants close in
distance. Sequential compactness on bounded sublevels identifies the weak limit, and the
variational interpolants then witness the upper bound for the relaxed slope.
-/

@[expose] public section

namespace GradientFlows

open Filter Set Topology EVIPaper.Sec2

variable {X : Type*} [MetricSpace X]

private theorem index_succ_of_pos (P : Partition) {t : ℝ} (ht : 0 < t) :
    P.index t = (P.index t - 1) + 1 := by
  have hn : P.index t ≠ 0 := fun h ↦ ht.not_ge (P.index_eq_zero_iff.mp h)
  omega

private theorem cell_of_pos (P : Partition) {t : ℝ} (ht : 0 < t) :
    t ∈ Ioc (P.t (P.index t - 1)) (P.t ((P.index t - 1) + 1)) := by
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
    (P.index_eq_iff (Nat.succ_pos (P.index t - 1))).mp (index_succ_of_pos P ht)

/-- Normalized variational interpolants exist for every partition of sufficiently small mesh. -/
theorem DeGiorgiSetting.exists_deGiorgiInterp {φ : X → EReal} {p τs m : ℝ} {us : X}
    (h : DeGiorgiSetting φ p τs us m) (P : Partition) (U : ℕ → X) (hP : P.mesh < τs) :
    ∃ V : ℝ → X, IsDeGiorgiInterp φ p P U V ∧ V 0 = U 0 := by
  have hex (t : ℝ) (ht : 0 < t) :
      (resolvent φ p (t - P.t (P.index t - 1)) (U (P.index t - 1))).Nonempty := by
    have hc := cell_of_pos P ht
    apply h.nonempty _ _ ⟨sub_pos.mpr hc.1, ?_⟩
    have hr := hc.2
    rw [P.t_succ] at hr
    exact (sub_le_iff_le_add'.mpr hr).trans_lt ((P.step_le_mesh _).trans_lt hP)
  refine ⟨fun t ↦ if ht : 0 < t then (hex t ht).choose else U 0, ?_, by simp⟩
  intro t ht
  simpa only [dite_eq_left ht] using (hex t ht).choose_spec

/-- Uniform bounds on the preceding nodes and their energies bound every normalized
variational interpolant on the same interval. The radius is uniform over partitions
whose mesh lies below a fixed subcritical step. -/
theorem DeGiorgiSetting.exists_bound_deGiorgiInterp {φ : X → EReal} {p τs m : ℝ} {us : X}
    (h : DeGiorgiSetting φ p τs us m) {b : ℝ} (hb : 0 < b) (hbτ : b < τs) (R S : ℝ) :
    ∃ K : ℝ, ∀ {P : Partition} {U : ℕ → X} {V : ℝ → X} {T : ℝ},
      P.mesh ≤ b → IsDeGiorgiInterp φ p P U V → V 0 = U 0 →
      (∀ t ∈ Icc 0 T, dist (P.interp U t) us ≤ R ∧ φ (P.interp U t) ≤ S) →
      ∀ t ∈ Icc 0 T, dist (V t) us ≤ K := by
  obtain ⟨A, hA, B, hB, hco⟩ := exists_le_mmFunctionalP_uniform h.one_lt hb hbτ h.coercive
  let C := max 0 ((S - m + B * R ^ p) / A)
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨C ^ p⁻¹ + R, ?_⟩
  intro P U V T hmesh hV hV0 hnodes t ht
  rcases ht.1.eq_or_lt with rfl | hpos
  · have hnode := (hnodes 0 ht).1
    rw [Partition.interp, P.index_eq_zero_iff.mpr (le_refl 0), hV0.symm] at hnode
    exact hnode.trans (le_add_of_nonneg_left (Real.rpow_nonneg hC _))
  let i := P.index t - 1
  have hcell := cell_of_pos P hpos
  have hδ : t - P.t i ∈ Ioc 0 b := by
    refine ⟨sub_pos.mpr hcell.1, ?_⟩
    have hr := hcell.2
    rw [P.t_succ] at hr
    exact (sub_le_iff_le_add'.mpr hr).trans ((P.step_le_mesh i).trans hmesh)
  obtain ⟨hR, hS⟩ := hnodes (P.t i) ⟨P.t_nonneg i, hcell.1.le.trans ht.2⟩
  rw [P.interp_t] at hR hS
  have hmin := (hV t hpos) (U i)
  rw [mmFunctionalP_self φ h.p_pos] at hmin
  have hcost := EReal.coe_le_coe_iff.mp ((hco _ hδ (U i) (V t)).trans (hmin.trans hS))
  have hpow : dist (V t) (U i) ^ p ≤ C := by
    apply le_trans _ (le_max_right _ _)
    apply (le_div_iff₀ hA).mpr
    have hBR := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hR h.p_pos.le) hB
    linarith only [hcost, hBR, mul_comm A (dist (V t) (U i) ^ p)]
  have hd := Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) hpow (inv_nonneg.mpr h.p_pos.le)
  rw [Real.rpow_rpow_inv dist_nonneg h.p_pos.ne'] at hd
  exact (dist_triangle _ (U i) us).trans (add_le_add hd hR)

/-- At each positive time the distance between the variational and discrete interpolants
tends to zero. The node estimate is applied on the enlarged time interval `[0,t+1]`. -/
theorem tendsto_dist_deGiorgiInterp {φ : X → EReal} {p τs m : ℝ} {us : X}
    (h : DeGiorgiSetting φ p τs us m) {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hV : ∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n))
    {S : ℝ} (hE : ∀ n, φ (U n 0) ≤ S)
    (hlocal : ∀ T, 0 ≤ T → ∃ R : ℝ, ∀ n, ∀ t ∈ Icc 0 T, dist ((P n).interp (U n) t) us ≤ R)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n ↦ dist (V n t) ((P n).interp (U n) t)) atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := hlocal (t + 1) (by linarith)
  have hp := h.p_pos
  have hp1 := sub_pos.mpr h.one_lt
  let d (n : ℕ) := dist (V n t) ((P n).interp (U n) t)
  let C := S - m + 2 ^ (p - 1) * coeffP p τs * R ^ p
  let B := 3 * 2 ^ (p - 1) * p
  have hpos : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hmesh
      (.of_forall fun n ↦ (P n).mesh_pos)
  have hnegpow := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr h.one_lt)).comp hpos
  have hsmall : ∀ᶠ n in atTop, 2 ^ p * coeffP p τs ≤ coeffP p (P n).mesh := by
    filter_upwards [hnegpow.eventually_ge_atTop (2 ^ p * coeffP p τs * p)] with n hn
    exact (le_div_iff₀ hp).mpr hn
  have hest : ∀ᶠ n in atTop, d n ^ p ≤ B * (P n).mesh ^ (p - 1) * C := by
    filter_upwards [hsmall, hmesh.eventually_lt_const zero_lt_one] with n hn hm
    let j := (P n).index t - 1
    have hij : (P n).index t = j + 1 := index_succ_of_pos _ ht
    have hnode (i : ℕ) (hi : i ≤ j + 1) : dist (U n i) us ^ p ≤ R ^ p := by
      have hti : (P n).t i ≤ t + 1 := calc
        (P n).t i ≤ (P n).t ((P n).index t) := (P n).t_strictMono.monotone (hij ▸ hi)
        _ ≤ t + (P n).mesh := (P n).t_index_le_add_mesh ht.le
        _ ≤ t + 1 := add_le_add le_rfl hm.le
      have hdist := hR n _ ⟨(P n).t_nonneg i, hti⟩
      rw [Partition.interp_t] at hdist
      exact Real.rpow_le_rpow dist_nonneg hdist hp.le
    have h0 : U n 0 ∈ dom φ := mem_dom.mpr ((hE n).trans_lt (EReal.coe_lt_top S))
    have hreal : (φ (U n 0)).toReal ≤ S := by
      apply EReal.coe_le_coe_iff.mp
      rw [EReal.coe_toReal (mem_dom.mp h0).ne (h.nb _)]
      exact hE n
    have he := dist_deGiorgiInterp_rpow_le h.nb h.one_lt h.pos h.coercive hn (hU n) h0 (hV n)
      hnode (cell_of_pos (P n) ht)
    change dist (V n t) (U n ((P n).index t)) ^ p ≤ _
    rw [hij]
    refine he.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · exact add_le_add (sub_le_sub_right hreal _) le_rfl
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (by norm_num) _))
        hp.le) (Real.rpow_nonneg (P n).mesh_pos.le _)
  have hm0 : Tendsto (fun n ↦ (P n).mesh ^ (p-1)) atTop (𝓝 0) := by
    simpa only [Real.zero_rpow hp1.ne'] using hmesh.rpow_const (Or.inr hp1.le)
  have hpow : Tendsto (fun n ↦ d n ^ p) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n ↦ Real.rpow_nonneg dist_nonneg _) hest
      (by simpa only [mul_zero, zero_mul] using (hm0.const_mul B).mul_const C)
  have hd (n) : (d n ^ p) ^ p⁻¹ = d n := Real.rpow_rpow_inv dist_nonneg hp.ne'
  simpa only [hd, Real.zero_rpow (inv_ne_zero hp.ne')] using
    hpow.rpow_const (Or.inr (inv_nonneg.mpr hp.le))

/-- If two sequences approach in distance and the second stays in a bounded energy
sublevel, they have the same limit for a compatible topology. -/
theorem IsCompatibleTopology.tendsto_of_dist_of_sublevel {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hc : SeqCompactBoundedSublevels σ φ)
    {w v : ℕ → X} {x : X} (hw : Tendsto w atTop (@nhds X σ x))
    (hd : Tendsto (fun n ↦ dist (v n) (w n)) atTop (𝓝 0)) (hb : SeqBounded v)
    (hE : ∃ S : ℝ, ∀ n, φ (v n) ≤ S) : Tendsto v atTop (@nhds X σ x) := by
  let : TopologicalSpace X := PseudoEMetricSpace.toUniformSpace.toTopologicalSpace
  obtain ⟨R, hR⟩ := hb
  obtain ⟨S, hS⟩ := hE
  have he : Tendsto (fun n ↦ edist (v n) (w n)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, edist_dist, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hd
  apply tendsto_of_subseq_tendsto
  intro ns hn
  obtain ⟨y, k, hk, hlim⟩ := hc (u := v ∘ ns) ⟨R, fun i j ↦ hR _ _⟩ ⟨S, fun i ↦ hS _⟩
  have hcomp := hn.comp hk.tendsto_atTop
  have hxy := hσ.edist_le_liminf hlim (hw.comp hcomp)
  have he' := (he.comp hcomp).liminf_eq
  have hyx : y = x := edist_eq_zero.mp (le_bot_iff.mp (hxy.trans he'.le))
  exact ⟨k, hyx ▸ hlim⟩

/-- **AGS Corollary 3.3.4**, (3.3.8) for the variational interpolant and the relaxed-slope
bound (3.3.11) at positive times for all real `p > 1`. -/
theorem deGiorgiInterp_tendsto_and_relaxedSlope {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hc : SeqCompactBoundedSublevels σ φ)
    {p τs m : ℝ} {us : X} (h : DeGiorgiSetting φ p τs us m)
    {P : ℕ → Partition} {U : ℕ → ℕ → X} {V : ℕ → ℝ → X} {u : ℝ → X}
    (hmesh : Tendsto (fun n ↦ (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n))
    (hV : ∀ n, IsDeGiorgiInterp φ p (P n) (U n) (V n)) (hV0 : ∀ n, V n 0 = U n 0)
    {S : ℝ} (hE : ∀ n, φ (U n 0) ≤ S)
    (hlocal : ∀ T, 0 ≤ T → ∃ R : ℝ, ∀ n, ∀ t ∈ Icc 0 T, dist ((P n).interp (U n) t) us ≤ R)
    (hu : ∀ t, 0 ≤ t → Tendsto (fun n ↦ (P n).interp (U n) t) atTop (@nhds X σ (u t))) :
    (∀ t, 0 ≤ t → Tendsto (fun n ↦ V n t) atTop (@nhds X σ (u t))) ∧
      ∀ t, 0 < t → relaxedSlope σ φ (u t) ≤
        liminf (fun n ↦ ((deGiorgiG φ p (P n) (U n) t ^ (p - 1) : ℝ) : EReal)) atTop := by
  have hdiff {t} (ht : 0 < t) := tendsto_dist_deGiorgiInterp h hmesh hU hV hE hlocal ht
  have henergy {t} (ht : 0 < t) (n) : φ (V n t) ≤ S := by
    have hcell := cell_of_pos (P n) ht
    exact ((le_of_mem_resolvent h.p_pos (sub_pos.mpr hcell.1) (hV n t ht)).trans
      ((hU n).antitone_energy h.p_pos (Nat.zero_le _))).trans (hE n)
  have hbounded {t} (ht : 0 < t) : ∃ B, ∀ n, dist (V n t) us ≤ B := by
    obtain ⟨R, hR⟩ := hlocal t ht.le
    obtain ⟨C, hC⟩ := (hdiff ht).bddAbove_range
    exact ⟨C + R, fun n ↦ (dist_triangle _ ((P n).interp (U n) t) _).trans
      (add_le_add (hC (mem_range_self n)) (hR n t ⟨ht.le, le_rfl⟩))⟩
  have hconv (t) (ht : 0 ≤ t) : Tendsto (fun n ↦ V n t) atTop (@nhds X σ (u t)) := by
    rcases ht.eq_or_lt with rfl | ht
    · simpa only [hV0, Partition.interp, fun n ↦ (P n).index_eq_zero_iff.mpr (le_refl 0)]
        using hu 0 le_rfl
    obtain ⟨B, hB⟩ := hbounded ht
    apply hσ.tendsto_of_dist_of_sublevel hc (hu t ht.le) (hdiff ht) _ ⟨S, henergy ht⟩
    exact ⟨B+B, fun n j ↦ (dist_triangle_right _ _ us).trans (add_le_add (hB n) (hB j))⟩
  refine ⟨hconv, fun t ht ↦ ?_⟩
  obtain ⟨B, hB⟩ := hbounded ht
  have hdist (n) : dist (V n t) (u t) ≤ B + dist us (u t) :=
    (dist_triangle _ us _).trans (add_le_add (hB n) le_rfl)
  let C := max (B + dist us (u t)) S
  have hC : ∃ D : ℝ, ∀ n, dist (V n t) (u t) ≤ D ∧ φ (V n t) ≤ D :=
    ⟨C, fun n ↦ ⟨(hdist n).trans (le_max_left _ _),
      (henergy ht n).trans (EReal.coe_le_coe_iff.mpr (le_max_right _ _))⟩⟩
  apply le_trans (b := liminf (fun n ↦ metricSlope φ (V n t)) atTop)
  · exact iInf₂_le_of_le (fun n ↦ V n t) (hconv t ht.le) (iInf_le _ hC)
  · refine liminf_le_liminf ?_
    filter_upwards [hmesh.eventually_lt_const h.pos] with n hn
    have hD : (dom φ).Nonempty := ⟨U n 0, mem_dom.mpr ((hE n).trans_lt (EReal.coe_lt_top _))⟩
    exact metricSlope_le_deGiorgiG h hD hn (hV n) ht

end GradientFlows
