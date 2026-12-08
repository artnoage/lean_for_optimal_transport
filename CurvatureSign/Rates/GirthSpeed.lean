module

public import CurvatureSign.Metric.RelaxedGrid
public import CurvatureSign.Rates.GirthDefect
public import MetricFlows.Limit
public import GradientFlows.Ch4.MainTheorem
public import GradientFlows.Ch1.SlopeUpperGradient

/-!
# Speeds, energy descent and full-cell residuals for the first-order estimate

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Real Filter Topology MeasureTheory EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows
open scoped ENNReal Interval

variable {X : Type*} [MetricSpace X]

/-- An exact uniform scheme and an EVI trajectory with common finite-slope
initial point, after reducing the convexity modulus to a nonpositive one. -/
structure ExactFlowComparison (φ : X → EReal) (ell h : ℝ) (U : ℕ → X) (u : ℝ → X) : Prop where
  neverBot : NeverBot φ
  lsc : LowerSemicontinuous φ
  convex : MSConvex φ (-ell)
  flow : IsEVISolution φ (-ell) u
  starts : StartsAt u (u 0)
  scheme : IsMMScheme φ h U
  initial : u 0 = U 0
  finiteSlope : metricSlope φ (U 0) < ⊤
  ell_nonneg : 0 ≤ ell
  step_pos : 0 < h
  small : ell*h ≤ 1/2

/-- Uniform slope, step and flow displacement bounds up to node N. -/
structure GridSpeedBounds (φ : X → EReal) (h M : ℝ) (U : ℕ → X) (u : ℝ → X) (N : ℕ) : Prop where
  nonneg : 0 ≤ M
  slope : ∀ j ≤ N, slopeR φ (U j) ≤ M
  step : ∀ j < N, dist (U j) (U (j+1)) ≤ M*h
  flow : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ (N : ℝ)*h → dist (u s) (u t) ≤ M*(t-s)

namespace ExactFlowComparison

variable {φ : X → EReal} {ell h : ℝ} {U : ℕ → X} {u : ℝ → X}

theorem mem_node (P : ExactFlowComparison φ ell h U u) (n : ℕ) : U n ∈ dom φ :=
  P.scheme.mem_dom P.step_pos n

theorem mem_flow (P : ExactFlowComparison φ ell h U u) {t : ℝ} (ht : 0 ≤ t) : u t ∈ dom φ := by
  rcases ht.eq_or_lt with hz | hp
  · subst t; rw [P.initial]; exact P.scheme.init_mem_dom
  · exact P.flow.mem_dom t hp

theorem finite_node_slope (P : ExactFlowComparison φ ell h U u) (n : ℕ) :
    metricSlope φ (U n) < ⊤ := by
  cases n with
  | zero => exact P.finiteSlope
  | succ n => exact (cp_euler_slope_step P.neverBot P.step_pos (P.scheme.step n)
      (P.mem_node n)).trans_lt (EReal.coe_lt_top _)

/-- The exact scheme's three one-step bounds. The two energy estimates
also give the lower and upper bounds on the full-cell residual. -/
theorem step_energy_slope (P : ExactFlowComparison φ ell h U u) (n : ℕ) :
    h*slopeR φ (U (n+1)) ≤ dist (U n) (U (n+1)) ∧
    (1/h-ell/2)*dist (U n) (U (n+1))^2 ≤ (φ (U n)).toReal - (φ (U (n+1))).toReal ∧
    (φ (U n)).toReal - (φ (U (n+1))).toReal ≤
      slopeR φ (U n)*dist (U n) (U (n+1)) + ell/2*dist (U n) (U (n+1))^2 := by
  obtain ⟨γ, hγ, hc⟩ := P.convex _ (P.mem_node n) _ (P.mem_node (n+1))
  have hs := ms_step_slope_toReal_le P.neverBot P.step_pos (P.scheme.step n) (P.mem_node n)
  have he := ms_step_energy_endpoint P.neverBot P.step_pos (P.scheme.step n) (P.mem_node n)
    hγ.reverse (endpointInequality_reverse hc)
  have hup := ms_slope_inequality_endpoint P.neverBot (neg_nonpos.mpr P.ell_nonneg) (P.mem_node n)
    (P.finite_node_slope n) (P.mem_node (n+1)) hγ hc
  refine ⟨by simpa only [slopeR, mul_comm h] using (le_div_iff₀ P.step_pos).mp hs, ?_, ?_⟩
  · convert he using 1
    field_simp [P.step_pos.ne']
    ring
  · simpa only [slopeR, neg_div, neg_mul, sub_neg_eq_add] using hup

/-- On a full good cell the integrated residual equals half of h times
the energy drop minus half the squared step. Its upper bound telescopes in the slopes. -/
theorem cell_residual_bounds (P : ExactFlowComparison φ ell h U u) (n : ℕ) :
    let a := dist (U n) (U (n+1));
    let q := (φ (U n)).toReal - (φ (U (n+1))).toReal;
    -(ell*h*a^2)/4 ≤ (h*q-a^2)/2 ∧
      (h*q-a^2)/2 ≤ h^2*(slopeR φ (U n)^2-slopeR φ (U (n+1))^2)/4 + ell*h*a^2/4 := by
  obtain ⟨hs, he, hu⟩ := P.step_energy_slope n
  have hh := P.step_pos
  have hlow := mul_le_mul_of_nonneg_left he hh.le
  have inv : h*(1/h) = 1 := by field_simp
  have hnew := (sq_le_sq₀ (mul_nonneg hh.le (slopeR_nonneg _ _)) dist_nonneg).mpr hs
  dsimp only
  constructor
  · linear_combination hlow/2 - (dist (U n) (U (n+1))^2/2)*inv
  · nlinarith only [mul_le_mul_of_nonneg_left hu hh.le, hnew,
      sq_nonneg (h*slopeR φ (U n) - dist (U n) (U (n+1)))]

/-- Up to a finite horizon every grid slope, step speed and flow increment
is controlled by exp(2 ell N h) times the initial slope. -/
theorem speed_bounds (P : ExactFlowComparison φ ell h U u) (N : ℕ) :
    GridSpeedBounds φ h (exp (2*ell*((N : ℝ)*h))*slopeR φ (U 0)) U u N := by
  have hh := P.step_pos
  have hell := P.ell_nonneg
  have hL := slopeR_nonneg φ (U 0)
  have hrel : IsRelaxedMMScheme φ h 0 U :=
    ⟨P.scheme.init_mem_dom, fun n ↦ isRelaxedMMStep_zero_iff.mpr (P.scheme.step n)⟩
  have hstep (n : ℕ) (hn : n < N) : dist (U n) (U (n+1)) ≤
      (exp (2*ell*((N : ℝ)*h))*slopeR φ (U 0))*h := by
    have H := hrel.dist_le_exp P.neverBot hh le_rfl hell P.convex (by simpa using P.small)
      P.finiteSlope n
    simp only [add_zero] at H
    have hi : ((n+1 : ℕ) : ℝ)*h ≤ (N : ℝ)*h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh.le
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*ell by positivity))
    nlinarith only [H, mul_le_mul_of_nonneg_right he (mul_nonneg hh.le hL)]
  refine ⟨mul_nonneg (Real.exp_pos _).le hL, ?_, hstep, ?_⟩
  · intro j hj
    cases j with
    | zero =>
      have he := Real.one_le_exp (show 0 ≤ 2*ell*((N:ℝ)*h) by positivity)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right he hL
    | succ j =>
      have H := (P.step_energy_slope j).1.trans (hstep j hj)
      exact le_of_mul_le_mul_left (H.trans_eq (mul_comm _ h)) hh
  · intro s t hs hst ht
    have hL0 : metricSlope φ (u 0) ≤ (slopeR φ (U 0) : EReal) := by
      rw [P.initial, coe_slopeR P.finiteSlope]
    have H := P.flow.dist_le_of_slope P.neverBot (neg_nonpos.mpr hell) P.starts
      (P.mem_flow le_rfl) hL0 hs hst
    rw [neg_neg, dist_comm] at H
    have he := Real.exp_le_exp.mpr (show ell*t ≤ 2*ell*((N : ℝ)*h) by
      nlinarith only [mul_le_mul_of_nonneg_left ht hell, mul_nonneg hell (by positivity : 0 ≤ (N:ℝ)*h)])
    nlinarith only [H, mul_le_mul_of_nonneg_right he (mul_nonneg (sub_nonneg.mpr hst) hL)]

/-- The same uniform bound controls the metric derivative almost everywhere. -/
theorem metric_speed_bound {M : ℝ} {N : ℕ} (H : GridSpeedBounds φ h M U u N) :
    ∀ᵐ t : ℝ, t ∈ Icc 0 ((N : ℝ)*h) → GradientFlows.metricDeriv u t ≤ ENNReal.ofReal M := by
  apply GradientFlows.metricDeriv_le_of_dist_le_integral (g := fun _ ↦ M)
    ordConnected_Icc continuous_const.locallyIntegrable
  intro s hs t ht hst
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using H.flow s t hs.1 hst ht.2

/-- Along a flow from finite energy the real energy is nonincreasing,
including comparisons with its initial value. -/
theorem flow_energy_antitone (P : ExactFlowComparison φ ell h U u) :
    AntitoneOn (fun t ↦ (φ (u t)).toReal) (Ici 0) := by
  intro s hs t _ hst
  rcases hs.eq_or_lt with hz | hp
  · subst s
    rcases hst.eq_or_lt with hz | ht
    · subst t; rfl
    · exact P.flow.energy_le_initial P.neverBot P.lsc P.starts (P.mem_flow le_rfl) ht
  · exact P.flow.energy_antitone P.neverBot P.lsc hp hst

/-- The actual flow energy satisfies the squared-speed and squared-slope
dissipation identities almost everywhere on positive times. -/
theorem flow_energy_dissipation (P : ExactFlowComparison φ ell h U u) :
    ∀ᵐ t : ℝ, 0 < t →
      (GradientFlows.metricDeriv u t)^2 = ((metricSlope φ (u t)).toENNReal)^2 ∧
      (GradientFlows.metricDeriv u t)^2 = ENNReal.ofReal (-deriv (fun s ↦ (φ (u s)).toReal) t) := by
  let E := fun s ↦ (φ (u s)).toReal
  have H := GradientFlows.IsEVISolution.isCurveOfMaximalSlope P.neverBot P.lsc P.flow
  obtain ⟨v, hv, hagree, hdis⟩ := H.ae_eq isOpen_Ioi ordConnected_Ioi (by norm_num)
    (GradientFlows.isWeakUpperGradient_metricSlope φ)
  have heq : ∀ᵐ t : ℝ, 0 < t → E t = v t := by
    filter_upwards [hagree] with t ht ht0
    simpa only [E, EReal.toReal_coe] using congrArg EReal.toReal (ht ht0)
  have hs : Dense {t : ℝ | 0 < t → E t = v t} := volume.dense_of_ae heq
  have diff {f : ℝ → ℝ} (hf : AntitoneOn f (Ioi 0)) :
      ∀ᵐ t : ℝ, 0 < t → DifferentiableAt ℝ f t := by
    have Hn : MonotoneOn (fun s ↦ -f s) (Ioi 0) := fun _ hx _ hy hxy ↦ neg_le_neg (hf hx hy hxy)
    filter_upwards [Hn.ae_differentiableWithinAt_of_mem] with t ht ht0
    simpa using ((ht ht0).differentiableAt (isOpen_Ioi.mem_nhds ht0)).neg
  have hE : AntitoneOn E (Ioi 0) := P.flow_energy_antitone.mono Ioi_subset_Ici_self
  filter_upwards [diff hE, diff hv, hdis] with t hdE hdv hdt ht
  have hfreq : ∃ᶠ y in 𝓝[>] t, E y - v y = 0 := by
    apply (nhdsGT_basis t).frequently_iff.mpr
    intro b hb
    obtain ⟨y, hy, hty⟩ := hs.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hb)
    exact ⟨y, hty, sub_eq_zero.mpr (hy (ht.trans hty.1))⟩
  have hd := deriv_zero_of_frequently_const (hfreq.filter_mono (nhdsGT_le_nhdsNE t))
  rw [deriv_fun_sub (hdE ht) (hdv ht), sub_eq_zero] at hd
  change _ ∧ _ = ENNReal.ofReal (-deriv E t)
  rw [hd]
  simpa only [show (2 : ℝ).conjExponent = 2 by norm_num [Real.conjExponent],
    ENNReal.rpow_two] using hdt ht

/-- The paper's horizon constant reaches the right-endpoint node ceil(T/h),
also for arbitrarily large mesh when the modulus is zero. -/
theorem horizon_speed_bounds (P : ExactFlowComparison φ ell h U u) {T : ℝ} (hT : 0 ≤ T)
    (hmesh : ell = 0 ∨ h ≤ 1/2) :
    GridSpeedBounds φ h (exp (2*ell*(T+2))*slopeR φ (U 0)) U u ⌈T/h⌉₊ := by
  let N := ⌈T/h⌉₊
  let M := exp (2*ell*((N : ℝ)*h))*slopeR φ (U 0)
  have H := P.speed_bounds N
  have hL := slopeR_nonneg φ (U 0)
  have hM : M ≤ exp (2*ell*(T+2))*slopeR φ (U 0) := by
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hL
    rcases hmesh with hzero | hh
    · simp [hzero]
    · have hN := ceil_div_mul_lt P.step_pos hT
      exact mul_le_mul_of_nonneg_left (by dsimp [N]; linarith) (mul_nonneg (by norm_num) P.ell_nonneg)
  exact ⟨H.nonneg.trans hM, fun n hn ↦ (H.slope n hn).trans hM,
    fun n hn ↦ (H.step n hn).trans (mul_le_mul_of_nonneg_right hM P.step_pos.le),
    fun s t hs hst ht ↦ (H.flow s t hs hst ht).trans (mul_le_mul_of_nonneg_right hM (sub_nonneg.mpr hst))⟩

end ExactFlowComparison
end CurvatureSign
