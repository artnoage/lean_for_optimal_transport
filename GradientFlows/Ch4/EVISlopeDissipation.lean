module

/- Written by codex. -/

public import GradientFlows.Ch4.Asymptotics
import EVIPaper.Sec2.MS.Apriori

/-!
# Metric slope and dissipation along an EVI solution with nonnegative convexity constant

Ambrosio, Gigli and Savaré, *Gradient Flows*, second edition (2008), Corollary 4.0.6
and Theorem 4.3.2, pp. 79, 94–95. A time-translation estimate for the integrated EVI
controls the metric slope at every positive time by the energy lost on any preceding
interval. This supplies the dissipation hypothesis in the regularising estimates.
-/

@[expose] public section

namespace GradientFlows

open EVIPaper.Sec2 Filter MeasureTheory Set Topology

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {u : ℝ → X} {lam : ℝ}

private theorem integral_affine_from (a h b m : ℝ) :
    ∫ r in a..a + h, (b + (r - a) * m) = h * b + h ^ 2 / 2 * m := by
  calc
    _ = ∫ r in a..a + h, (b - a * m - (-m) * r) := by
      apply intervalIntegral.integral_congr
      intro r _
      ring
    _ = _ := by rw [integral_affine]; ring

/-- Bound the forward increment at `T` by integrating the EVI against earlier points of
its own trajectory. The integral of the translated energy primitive has two endpoint terms. -/
private theorem increment_sq_le_energy_drop (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) {s T h : ℝ} (hs : 0 < s) (hst : s ≤ T) (hh : 0 < h) :
    (T - s) * dist (u (T + h)) (u T) ^ 2 ≤ h ^ 2 * ((φ (u s)).toReal - (φ (u (T + h))).toReal) := by
  let E := fun r ↦ (φ (u r)).toReal
  let F := fun r ↦ ∫ z in s..r, E z
  let D := dist (u (T + h)) (u T)
  have hF : ContinuousOn F (Icc s (T + h)) := hu.continuousOn_primitive hs (by linarith)
  have hi {a b : ℝ} (ha : s ≤ a) (hab : a ≤ b) (hb : b ≤ T + h) : IntervalIntegrable F volume a b :=
    (hF.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
  have hinc {r : ℝ} (hr : r ∈ Icc s T) : F (r + h) - F r ≤ h * E r - 1 / 2 * D ^ 2 := by
    have hrpos := hs.trans_le hr.1
    have hcontr := evi_contraction (hu.shift hh.le) hu hrpos hr.2
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul] at hcontr
    have hsquare := pow_le_pow_left₀ dist_nonneg hcontr 2
    have henergy := hu.integral_energy_le hrpos hh
    simp only [zero_div, zero_mul, sub_zero] at henergy
    change (∫ z in s..r + h, E z) - (∫ z in s..r, E z) ≤ _
    rw [hu.primitive_sub hs hr.1 (by linarith)]
    dsimp only [D, E] at *
    linarith only [hsquare, henergy]
  have hFsh : IntervalIntegrable (fun r ↦ F (r + h)) volume s T := by
    simpa using (hi (a := s + h) (by linarith) (by linarith) le_rfl).comp_add_right h
  have hFst := hi (a := s) le_rfl hst (by linarith)
  have hE : IntervalIntegrable E volume s T := hu.intervalIntegrable s T hs hst
  have hmid := intervalIntegral.integral_mono_on hst (hFsh.sub hFst)
    ((hE.const_mul h).sub intervalIntegrable_const) (fun _ hr ↦ hinc hr)
  rw [intervalIntegral.integral_sub hFsh hFst, integral_shift_sub hst hh.le (hi le_rfl (by linarith) le_rfl),
    intervalIntegral.integral_sub (hE.const_mul h) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmid
  have hupper := intervalIntegral.integral_mono_on (a := s) (b := s + h) (by linarith)
    (hi le_rfl (by linarith) (by linarith))
    (Continuous.intervalIntegrable (u := fun r ↦ 0 + (r - s) * E s) (by fun_prop) _ _) (by
      intro r hr
      have hm := intervalIntegral.integral_mono_on hr.1 (hu.intervalIntegrable s r hs hr.1)
        (intervalIntegrable_const (c := E s)) (fun z hz ↦ hu.energy_antitone hnb hlsc hs hz.1)
      simpa only [F, E, intervalIntegral.integral_const, smul_eq_mul, zero_add] using hm)
  have hlower := intervalIntegral.integral_mono_on (a := T) (b := T + h) (by linarith)
    (Continuous.intervalIntegrable (u := fun r ↦ F T + (r - T) * E (T + h)) (by fun_prop) _ _)
    (hi hst (by linarith) le_rfl) (by
      intro r hr
      have hm := intervalIntegral.integral_mono_on hr.1 (intervalIntegrable_const (c := E (T + h)))
        (hu.intervalIntegrable T r (hs.trans_le hst) hr.1)
        (fun z hz ↦ hu.energy_antitone hnb hlsc ((hs.trans_le hst).trans_le hz.1) (hz.2.trans hr.2))
      rw [intervalIntegral.integral_const, smul_eq_mul, ← hu.primitive_sub hs hst hr.1] at hm
      change F T + (r - T) * E (T + h) ≤ F r
      change (r - T) * E (T + h) ≤ F r - F T at hm
      linarith)
  rw [integral_affine_from] at hupper hlower
  change (∫ r in T..T + h, F r) - (∫ r in s..s + h, F r) ≤ h * F T - (T - s) * (1 / 2 * D ^ 2) at hmid
  change (T - s) * D ^ 2 ≤ h ^ 2 * (E s - E (T + h))
  linarith only [hmid, hupper, hlower]

private theorem metricSlope_le_sqrt_drop (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hu : IsEVISolution φ 0 u) {s T : ℝ} (hs : 0 < s) (hst : s < T) :
    metricSlope φ (u T) ≤ ((Real.sqrt (((φ (u s)).toReal - (φ (u T)).toReal) / (T - s)) : ℝ) : EReal) := by
  let E := fun r ↦ (φ (u r)).toReal
  let M := fun r ↦ Real.sqrt ((E s - E r) / (T - s))
  have hT := hs.trans hst
  have hdiff := sub_pos.mpr hst
  have hobserver (v : X) (hv : v ∈ dom φ) : E T - (φ v).toReal ≤ M T * dist (u T) v := by
    have hEt : Tendsto E (𝓝[>] T) (𝓝 (E T)) := (hu.continuousWithinAt_energy hnb hlsc hT).tendsto
    have hMt : Tendsto M (𝓝[>] T) (𝓝 (M T)) :=
      (Real.continuous_sqrt.tendsto _).comp ((tendsto_const_nhds.sub hEt).div_const _)
    refine le_of_tendsto_of_tendsto (hEt.sub_const _) (hMt.mul_const _) ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hrT : T < r := hr
    have hh := sub_pos.mpr hrT
    have hincr := increment_sq_le_energy_drop hnb hlsc hu hs hst.le hh
    rw [add_sub_cancel] at hincr
    have hspeed : dist (u r) (u T) / (r - T) ≤ M r := by
      apply Real.le_sqrt_of_sq_le
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hh) hdiff]
      simpa only [E, mul_comm] using hincr
    have hE := prelim_eq_expEVI hnb hlsc hu hv hT hrT.le
    simp only [ExpEVIInequality, neg_zero, zero_mul, Real.exp_zero, mul_one, expWeight,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hE
    have htri := dist_triangle (u T) (u r) v
    rw [dist_comm (u T) (u r)] at htri
    have hsq : dist (u T) v ^ 2 - dist (u r) v ^ 2 ≤ 2 * dist (u r) (u T) * dist (u T) v := by
      nlinarith only [mul_le_mul_of_nonneg_right htri (dist_nonneg : 0 ≤ dist (u T) v),
        sq_nonneg (dist (u T) v - dist (u r) v)]
    have hsec : E r - (φ v).toReal ≤ dist (u r) (u T) / (r - T) * dist (u T) v := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hh]
      dsimp only [E]
      linarith only [hE, hsq]
    exact hsec.trans (mul_le_mul_of_nonneg_right hspeed dist_nonneg)
  apply metricSlope_le_of_eventually_le hnb (hu.mem_dom T hT) (Real.sqrt_nonneg _)
  intro ε hε
  filter_upwards with v hv
  exact (hobserver v hv).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) dist_nonneg)

/-- An EVI solution with `λ ≥ 0` has finite metric slope at positive times. Its squared slope at
the end of an interval, multiplied by the interval length, is bounded by the energy drop. -/
theorem IsEVISolution.metricSlope_dissipation_of_nonneg (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : 0 ≤ lam) (hsol : IsEVISolution φ lam u) {T : ℝ} (hT : 0 < T) :
    metricSlope φ (u T) < ⊤ ∧ ∀ s ∈ Ioc 0 T,
      (T - s) * (metricSlope φ (u T)).toReal ^ 2 ≤ (φ (u s)).toReal - (φ (u T)).toReal := by
  have hu := hsol.mono_lam hlam
  refine ⟨(metricSlope_le_sqrt_drop hnb hlsc hu (half_pos hT) (half_lt_self hT)).trans_lt
    (EReal.coe_lt_top _), ?_⟩
  intro s hs
  rcases hs.2.eq_or_lt with rfl | hst
  · simp
  have h := metricSlope_toReal_le (metricSlope_le_sqrt_drop hnb hlsc hu hs.1 hst)
  have hsq := pow_le_pow_left₀ (EReal.toReal_nonneg (metricSlope_nonneg φ (u T))) h 2
  have hE := hu.energy_antitone hnb hlsc hs.1 hst.le
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hE) (sub_nonneg.mpr hst.le)),
    le_div_iff₀ (sub_pos.mpr hst), mul_comm] at hsq
  exact hsq

/-- **AGS (4.3.4), first inequality.** The distance travelled since the initial time
controls the metric slope at every positive time. -/
theorem IsEVISolution.metricSlope_le_dist_start_div (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : 0 ≤ lam) (hu : IsEVISolution φ lam u) {x : X} (hx : StartsAt u x) {T : ℝ} (hT : 0 < T) :
    metricSlope φ (u T) ≤ ((dist x (u T) / T : ℝ) : EReal) := by
  obtain ⟨hfin, hdiss⟩ := IsEVISolution.metricSlope_dissipation_of_nonneg hnb hlsc hlam hu hT
  have h := IsEVISolution.half_sq_mul_le_of_evi_zero (g := fun r ↦ (metricSlope φ (u r)).toReal)
    (hu.mono_lam hlam) hx hT hdiss (hu.mem_dom T hT)
  simp only [sub_self, mul_zero, zero_add, dist_self, zero_pow (by decide : 2 ≠ 0),
    sub_zero] at h
  rw [← EReal.coe_toReal hfin.ne (ne_of_gt (EReal.bot_lt_zero.trans_le (metricSlope_nonneg _ _))),
    EReal.coe_le_coe_iff, le_div_iff₀ hT]
  apply (sq_le_sq₀ (mul_nonneg (EReal.toReal_nonneg (metricSlope_nonneg _ _)) hT.le) dist_nonneg).mp
  linarith only [h]

/-- **AGS (4.0.18), slope decay.** At time `T > 0` the metric slope is at most the initial
distance to any finite minimizer divided by `T`. -/
theorem IsEVISolution.metricSlope_le_dist_minimizer_div (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : 0 ≤ lam) (hu : IsEVISolution φ lam u) {x v : X} (hx : StartsAt u x) (hv : v ∈ dom φ)
    (hmin : ∀ z, φ v ≤ φ z) {T : ℝ} (hT : 0 < T) :
    metricSlope φ (u T) ≤ ((dist x v / T : ℝ) : EReal) := by
  obtain ⟨hfin, hdiss⟩ := IsEVISolution.metricSlope_dissipation_of_nonneg hnb hlsc hlam hu hT
  rw [← EReal.coe_toReal hfin.ne (ne_of_gt (EReal.bot_lt_zero.trans_le (metricSlope_nonneg _ _))),
    EReal.coe_le_coe_iff]
  exact IsEVISolution.slope_le_div_of_minimizer (g := fun r ↦ (metricSlope φ (u r)).toReal)
    hnb (hu.mono_lam hlam) hx hT hdiss hv hmin

/-- **AGS (4.0.12) and (4.3.4), second inequality.** A finite-slope comparison point
gives a bound on the actual metric slope of the trajectory. -/
theorem IsEVISolution.metricSlope_sq_le_of_convex (hnb : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : 0 ≤ lam) (hconv : HasConvexMMFunctional φ lam) (hu : IsEVISolution φ lam u)
    {x : X} (hx : StartsAt u x)
    {T : ℝ} (hT : 0 < T) {v : X} (hv : v ∈ dom φ) (hfin : metricSlope φ v ≠ ⊤) :
    (metricSlope φ (u T)).toReal ^ 2 ≤ (metricSlope φ v).toReal ^ 2 + dist x v ^ 2 / T ^ 2 :=
  IsEVISolution.slope_sq_le_of_convex (g := fun r ↦ (metricSlope φ (u r)).toReal)
    hnb (hconv.mono hlam) (hu.mono_lam hlam) hx hT
    (IsEVISolution.metricSlope_dissipation_of_nonneg hnb hlsc hlam hu hT).2 hv hfin

end GradientFlows
