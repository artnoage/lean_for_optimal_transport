module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec8.SublevelRegularity
public import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec2.MS.DiniMinorant

/-! codex. At every positive time the forward metric speed bounds the ambient descending
slope of a sublevel EVI trajectory. This estimate supplies the finite slope used in the
interior pressure estimate for power flows. -/

@[expose] public section

namespace EVIPaper.Sec8.IsBaseSolution

open Filter Set Topology Sec2

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {C κ : ℝ} {u : ℝ → X}

private theorem dist_sq_sub_lower (x y z : X) :
    -2 * dist x z * dist y x ≤ dist y z ^ 2 - dist x z ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (dist_triangle x y z) (dist_nonneg (x := x) (y := z))
  rw [dist_comm x y] at h
  nlinarith [sq_nonneg (dist y z - dist x z)]

/-- The EVI tested at a fixed observer bounds the energy difference by the forward
speed times distance and the curvature correction, at every positive time. -/
theorem energy_sub_le_metricSpeed (h : IsBaseSolution φ C κ u) (hb : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {t : ℝ} (ht : 0 < t) {z : X} (hz : z ∈ sublevel φ C) :
    (φ (u t)).toReal - (φ z).toReal ≤
      metricSpeed u t * dist (u t) z - κ / 2 * dist (u t) z ^ 2 := by
  let q := fun n : ℕ ↦ (n : ℝ) * dist (u (t + 1 / n)) (u t)
  have hq₀ : IsBoundedUnder (· ≥ ·) atTop q := by
    refine ⟨0, ?_⟩
    change ∀ᶠ n : ℕ in atTop, 0 ≤ q n
    exact Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) dist_nonneg
  have hupper := eventually_forward_metric_quotient_le
    (h.sub_restrict_lipschitzOn hb hlsc (b := t + 1) ht) (show t ∈ Ico t (t + 1) by
      exact ⟨le_rfl, lt_add_one t⟩)
  obtain ⟨s, hs, hsTop⟩ := exists_seq_tendsto_liminf (u := q)
    (isCoboundedUnder_ge_of_eventually_le atTop hupper) hq₀
  have hq : Tendsto (fun n ↦ q (s n)) atTop (𝓝 (metricSpeed u t)) := by
    simpa [metricSpeed, ht, q, Function.comp_def] using hs
  have hinc : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact one_div_pos.mpr (Nat.cast_pos.mpr hn)
  let d := dist (u t) z
  let b := 2 * ((φ z).toReal - (φ (u t)).toReal - κ / 2 * d ^ 2)
  have hdini : upperRightDini (fun r ↦ dist (u r) z ^ 2) t ≤ (b : EReal) :=
    dini_le_twice_sub_of_half_mul_add_le (h.dini hb hlsc hz ht)
  have hlim : -2 * d * metricSpeed u t ≤ b := by
    apply le_of_forall_gt_imp_ge_of_dense
    intro c hc
    have hev := eventually_lt_of_limsup_lt (hdini.trans_lt (EReal.coe_lt_coe_iff.mpr hc))
    apply le_of_tendsto (hq.const_mul (-2 * d))
    filter_upwards [(hinc.comp hsTop).eventually hev, hsTop.eventually (eventually_gt_atTop 0)]
      with n he hn
    have hpos : 0 < (s n : ℝ) := Nat.cast_pos.mpr hn
    have hreal := EReal.coe_lt_coe_iff.mp he
    change (dist (u (t + 1 / (s n : ℝ))) z ^ 2 - d ^ 2) / (1 / (s n : ℝ)) < c at hreal
    have hdrop := dist_sq_sub_lower (u t) (u (t + 1 / (s n : ℝ))) z
    change -2 * d * ((s n : ℝ) * dist (u (t + 1 / (s n : ℝ))) (u t)) ≤ c
    rw [div_div_eq_mul_div, div_one] at hreal
    calc _ = (-2 * d * dist (u (t + 1 / (s n : ℝ))) (u t)) * (s n : ℝ) := by ring
         _ ≤ _ := (mul_le_mul_of_nonneg_right hdrop hpos.le).trans hreal.le
  dsimp [b, d] at hlim
  linarith

/-- The ambient metric slope is finite at every positive time and bounded by the forward
metric speed, even when the available EVI observers lie in a single sublevel. -/
theorem metricSlope_le_metricSpeed (h : IsBaseSolution φ C κ u) (hb : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) {t : ℝ} (ht : 0 < t) :
    metricSlope φ (u t) ≤ (metricSpeed u t : EReal) := by
  apply metricSlope_le_of_eventually_le hb (h.mem_dom ht.le) (metricSpeed_nonneg u t)
  intro ε hε
  have hnear : ∀ᶠ z in 𝓝[≠] (u t), -κ / 2 * dist (u t) z < ε := by
    have hcont : Continuous (fun z ↦ -κ / 2 * dist (u t) z) :=
      continuous_const.mul (continuous_const.dist continuous_id)
    apply mem_nhdsWithin_of_mem_nhds
    exact hcont.continuousAt (gt_mem_nhds (by simpa using hε))
  filter_upwards [hnear] with z hsmall hdom
  by_cases hz : z ∈ sublevel φ C
  · have hsupport := h.energy_sub_le_metricSpeed hb hlsc ht hz
    nlinarith [mul_le_mul_of_nonneg_right hsmall.le (dist_nonneg (x := u t) (y := z))]
  · have hle : φ (u t) ≤ φ z := (h.mem t ht.le).trans (le_of_not_ge hz)
    have hle' := EReal.toReal_le_toReal hle (hb _) hdom.ne
    exact (sub_nonpos.mpr hle').trans
      (mul_nonneg (add_nonneg (metricSpeed_nonneg u t) hε.le) dist_nonneg)

end EVIPaper.Sec8.IsBaseSolution
