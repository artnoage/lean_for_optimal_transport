module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch8.Caratheodory

/-!
# Differentiability of flows with respect to the initial point

For an autonomous field `W` on a finite-dimensional space with bounded, uniformly continuous derivative
`DW` (`C1Field W DW L`), the forward flow `Φ_t(z)` on `[0, H]` (`C1Field.flow`) is differentiable in `z` with
derivative the Jacobian `J_t(z)`, the solution of `J′ = DW(Φ_t(z)) J`, `J_0 = id` (`C1Field.hasFDerivAt_flow`);
`J` is continuous in `(t, z)` (`C1Field.continuousOn_jac`), uniformly in `t` (`C1Field.jac_uniform`), and
`‖J_t‖ ≤ exp(LH)`; the flow has the semigroup property (`C1Field.flow_add`) and is jointly continuous.

The dual function `ϕ(z) = −∫_0^H ψ(Φ_τ z) dτ` of a `C¹` function `ψ` with bounded continuous derivative
(`C1Field.dualFun`) is `C¹` (`C1Field.contDiff_dualFun`), has compact support when `ψ` does and `W` is
bounded (`C1Field.hasCompactSupport_dualFun`), and solves the transport equation
`Dϕ(z) W(z) = ψ(z) − ψ(Φ_H z)` (`C1Field.dualDeriv_apply_field`). For the space–time field
`(x, τ) ↦ (w_τ(x), 1)` this is AGS Remark 8.1.5 with `ϕ_T = 0` (`C1Field.dualDeriv_apply_timeField`,
`C1Field.dualFun_eq_zero_of_le`). Mathlib has no such theorem. It is needed for the backward transport equation of
AGS Remark 8.1.5, whose solutions are the test functions of the duality proof of Proposition 8.1.7; a
time-dependent field `w` is handled through the autonomous field `(x, τ) ↦ (w(τ, x), 1)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace GradientFlows

section FlowDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- An autonomous `C¹` field with bounded, uniformly continuous derivative. -/
structure C1Field (W : F → F) (DW : F → F →L[ℝ] F) (L : ℝ) : Prop where
  hasFDerivAt : ∀ z, HasFDerivAt W (DW z) z
  norm_le : ∀ z, ‖DW z‖ ≤ L
  uniformContinuous : UniformContinuous DW

variable {W : F → F} {DW : F → F →L[ℝ] F} {L : ℝ}

theorem C1Field.nonneg (h : C1Field W DW L) : 0 ≤ L := (norm_nonneg _).trans (h.norm_le 0)

theorem C1Field.differentiable (h : C1Field W DW L) : Differentiable ℝ W :=
  fun z ↦ (h.hasFDerivAt z).differentiableAt

theorem C1Field.lipschitz (h : C1Field W DW L) : ∀ x y, ‖W x - W y‖ ≤ L * ‖x - y‖ := by
  have hl : LipschitzWith L.toNNReal W := lipschitzWith_of_nnnorm_fderiv_le h.differentiable
    fun z ↦ by
      rw [← NNReal.coe_le_coe, coe_nnnorm, (h.hasFDerivAt z).fderiv, Real.coe_toNNReal _ h.nonneg]
      exact h.norm_le z
  intro x y
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact (hl.dist_le_mul x y).trans_eq (by rw [Real.coe_toNNReal _ h.nonneg])

/-- Uniform first-order expansion: `‖W b − W a − DW a (b − a)‖ ≤ ε ‖b − a‖` for `‖b − a‖ < δ`. -/
theorem C1Field.uniform_expansion (h : C1Field W DW L) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ a b : F, ‖b - a‖ < δ → ‖W b - W a - DW a (b - a)‖ ≤ ε * ‖b - a‖ := by
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous ε hε
  refine ⟨δ, hδ, fun a b hab ↦ ?_⟩
  refine (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le'
    (fun x _ ↦ (h.hasFDerivAt x).differentiableAt) (fun x hx ↦ ?_) (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  rw [(h.hasFDerivAt x).fderiv, ← dist_eq_norm]
  refine (hδε ?_).le
  rw [dist_eq_norm]
  calc ‖x - a‖ ≤ ‖b - a‖ := by
        obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
        rw [show s • a + t • b - a = t • (b - a) by
          rw [show s = 1 - t by linarith]; simp only [sub_smul, one_smul, smul_sub]; abel,
          norm_smul, Real.norm_of_nonneg ht]
        exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
    _ < δ := hab

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ F] in
theorem C1Field.caratheodoryOn (h : C1Field W DW L) (H : ℝ) :
    CaratheodoryOn (fun _ ↦ W) (fun _ ↦ L) 0 H where
  measurable := (h.differentiable.continuous.measurable).comp measurable_snd
  nonneg _ _ := h.nonneg
  lip _ _ := h.lipschitz
  integrable_lip := intervalIntegrable_const
  integrable_zero := intervalIntegrable_const

omit [MeasurableSpace F] [BorelSpace F] in
/-- The linearised field `J ↦ DW(γ(t)) ∘ J` along a continuous curve `γ`. -/
theorem C1Field.caratheodoryOn_linear (h : C1Field W DW L) {γ : ℝ → F} (hγ : Continuous γ)
    (H : ℝ) : CaratheodoryOn (fun t (J : F →L[ℝ] F) ↦ (DW (γ t)).comp J) (fun _ ↦ L) 0 H where
  measurable := by
    have : Continuous fun p : ℝ × (F →L[ℝ] F) ↦ (DW (γ p.1)).comp p.2 :=
      (h.uniformContinuous.continuous.comp (hγ.comp continuous_fst)).clm_comp continuous_snd
    exact this.measurable
  nonneg _ _ := h.nonneg
  lip t _ J K := by
    rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))
  integrable_lip := intervalIntegrable_const
  integrable_zero := by simp

/-- The flow `Φ_t(z)` of `W` on `[0, H]` (forward in time). -/
noncomputable def C1Field.flow (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) : ℝ → F :=
  (h.caratheodoryOn H).solution hH z

theorem C1Field.continuous_flow (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) :
    Continuous (h.flow hH z) := (h.caratheodoryOn H).continuous_solution hH z

theorem C1Field.flow_eq (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) :
    ∀ t ∈ Icc 0 H, h.flow hH z t = z + ∫ τ in (0 : ℝ)..t, W (h.flow hH z τ) :=
  (h.caratheodoryOn H).solution_eq hH z

/-- The Jacobian `J_t(z)`, the solution of `J′ = DW(Φ_t(z)) J`, `J_0 = id`. -/
noncomputable def C1Field.jac (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) : ℝ → F →L[ℝ] F :=
  (h.caratheodoryOn_linear (h.continuous_flow hH z) H).solution hH (ContinuousLinearMap.id ℝ F)

theorem C1Field.continuous_jac (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) :
    Continuous (h.jac hH z) :=
  (h.caratheodoryOn_linear (h.continuous_flow hH z) H).continuous_solution hH _

theorem C1Field.jac_eq (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) :
    ∀ t ∈ Icc 0 H, h.jac hH z t = ContinuousLinearMap.id ℝ F +
      ∫ τ in (0 : ℝ)..t, (DW (h.flow hH z τ)).comp (h.jac hH z τ) :=
  (h.caratheodoryOn_linear (h.continuous_flow hH z) H).solution_eq hH _

theorem C1Field.norm_flow_sub_le (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (y z : F) {t : ℝ}
    (ht : t ∈ Icc 0 H) : ‖h.flow hH y t - h.flow hH z t‖ ≤ ‖y - z‖ * Real.exp (L * H) := by
  have := (h.caratheodoryOn H).norm_sub_le (h.continuous_flow hH y) (h.continuous_flow hH z)
    (h.flow_eq hH y) (h.flow_eq hH z) t ht
  refine this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  exact mul_le_mul_of_nonneg_left ht.2 h.nonneg

theorem C1Field.norm_jac_le (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) {t : ℝ}
    (ht : t ∈ Icc 0 H) : ‖h.jac hH z t‖ ≤ Real.exp (L * H) := by
  have h0 : ∀ s ∈ Icc (0 : ℝ) H, (fun _ : ℝ ↦ (0 : F →L[ℝ] F)) s =
      0 + ∫ τ in (0 : ℝ)..s, (DW (h.flow hH z τ)).comp ((fun _ : ℝ ↦ (0 : F →L[ℝ] F)) τ) := by
    intro s _; simp
  have := (h.caratheodoryOn_linear (h.continuous_flow hH z) H).norm_sub_le (h.continuous_jac hH z)
    continuous_const (h.jac_eq hH z) h0 t ht
  rw [sub_zero, sub_zero] at this
  refine this.trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  calc ‖ContinuousLinearMap.id ℝ F‖ * Real.exp (t * L) ≤ 1 * Real.exp (L * H) :=
        mul_le_mul (ContinuousLinearMap.norm_id_le) (Real.exp_le_exp.2 (by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left ht.2 h.nonneg)) (Real.exp_pos _).le
          zero_le_one
    _ = Real.exp (L * H) := one_mul _

/-- **Differentiability of the flow in the initial point**: `D_z Φ_t(z) = J_t(z)`. -/
theorem C1Field.hasFDerivAt_flow (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) {t : ℝ}
    (ht : t ∈ Icc 0 H) : HasFDerivAt (fun y ↦ h.flow hH y t) (h.jac hH z t) z := by
  set K := Real.exp (L * H)
  have hK : 0 < K := Real.exp_pos _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set ε := c / ((H + 1) * K * K)
  have hε : 0 < ε := by positivity
  obtain ⟨δ, hδ, hexp⟩ := h.uniform_expansion hε
  filter_upwards [Metric.ball_mem_nhds (0 : F) (div_pos hδ hK)] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  set y := z + v
  have hyz : y - z = v := add_sub_cancel_left z v
  set J := h.jac hH z
  set r : ℝ → F := fun s ↦ h.flow hH y s - h.flow hH z s - J s v
  have hXc := h.continuous_flow hH y
  have hZc := h.continuous_flow hH z
  have hJc := h.continuous_jac hH z
  have hclose : ∀ s ∈ Icc (0 : ℝ) H, ‖h.flow hH y s - h.flow hH z s‖ ≤ K * ‖v‖ := fun s hs ↦ by
    rw [mul_comm, ← hyz]; exact h.norm_flow_sub_le hH y z hs
  have hsmall : ∀ s ∈ Icc (0 : ℝ) H, ‖h.flow hH y s - h.flow hH z s‖ < δ := fun s hs ↦
    (hclose s hs).trans_lt (by rwa [lt_div_iff₀' hK] at hv)
  have hrec : ∀ s ∈ Icc (0 : ℝ) H, ‖r s‖ ≤ ε * H * K * ‖v‖ + ∫ τ in (0 : ℝ)..s, L * ‖r τ‖ := by
    intro s hs
    have hi1 : IntervalIntegrable (fun τ ↦ W (h.flow hH y τ)) volume 0 s :=
      (h.differentiable.continuous.comp hXc).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun τ ↦ W (h.flow hH z τ)) volume 0 s :=
      (h.differentiable.continuous.comp hZc).intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun τ ↦ (DW (h.flow hH z τ)).comp (J τ)) volume 0 s :=
      ((h.uniformContinuous.continuous.comp hZc).clm_comp hJc).intervalIntegrable _ _
    have hDWc : Continuous fun τ ↦ DW (h.flow hH z τ) := h.uniformContinuous.continuous.comp hZc
    have hrc : Continuous r := (hXc.sub hZc).sub (hJc.clm_apply continuous_const)
    have hA : ∀ τ ∈ Icc (0 : ℝ) H, ‖W (h.flow hH y τ) - W (h.flow hH z τ) -
        DW (h.flow hH z τ) (h.flow hH y τ - h.flow hH z τ)‖ ≤ ε * (K * ‖v‖) := fun τ hτ ↦
      (hexp _ _ (hsmall τ hτ)).trans (mul_le_mul_of_nonneg_left (hclose τ hτ) hε.le)
    have hAc : Continuous fun τ ↦ W (h.flow hH y τ) - W (h.flow hH z τ) -
        DW (h.flow hH z τ) (h.flow hH y τ - h.flow hH z τ) :=
      ((h.differentiable.continuous.comp hXc).sub (h.differentiable.continuous.comp hZc)).sub
        (hDWc.clm_apply (hXc.sub hZc))
    have hBc : Continuous fun τ ↦ DW (h.flow hH z τ) (r τ) := hDWc.clm_apply hrc
    have hjs : J s = ContinuousLinearMap.id ℝ F +
        ∫ τ in (0 : ℝ)..s, (DW (h.flow hH z τ)).comp (J τ) := h.jac_eq hH z s hs
    have hr_eq : r s = (∫ τ in (0 : ℝ)..s, (W (h.flow hH y τ) - W (h.flow hH z τ) -
        DW (h.flow hH z τ) (h.flow hH y τ - h.flow hH z τ))) +
        ∫ τ in (0 : ℝ)..s, DW (h.flow hH z τ) (r τ) := by
      have hJv : J s v = v + ∫ τ in (0 : ℝ)..s, DW (h.flow hH z τ) (J τ v) := by
        rw [hjs, FunLike.coe_add, Pi.add_apply, ContinuousLinearMap.intervalIntegral_apply hi3]
        rfl
      have hi4 : IntervalIntegrable (fun τ ↦ DW (h.flow hH z τ) (J τ v)) volume 0 s :=
        (hDWc.clm_apply (hJc.clm_apply continuous_const)).intervalIntegrable _ _
      calc r s = (∫ τ in (0 : ℝ)..s, W (h.flow hH y τ)) - (∫ τ in (0 : ℝ)..s, W (h.flow hH z τ)) -
            ∫ τ in (0 : ℝ)..s, DW (h.flow hH z τ) (J τ v) := by
            simp only [r]
            rw [h.flow_eq hH y s hs, h.flow_eq hH z s hs, hJv]
            rw [show y = z + v from rfl]
            abel
        _ = ∫ τ in (0 : ℝ)..s, (W (h.flow hH y τ) - W (h.flow hH z τ) -
              DW (h.flow hH z τ) (J τ v)) := by
            rw [intervalIntegral.integral_sub (hi1.sub hi2) hi4, intervalIntegral.integral_sub hi1 hi2]
        _ = ∫ τ in (0 : ℝ)..s, ((W (h.flow hH y τ) - W (h.flow hH z τ) -
              DW (h.flow hH z τ) (h.flow hH y τ - h.flow hH z τ)) +
              DW (h.flow hH z τ) (r τ)) := by
            refine intervalIntegral.integral_congr fun τ _ ↦ ?_
            simp only [r, map_sub]
            abel
        _ = _ := intervalIntegral.integral_add (hAc.intervalIntegrable _ _) (hBc.intervalIntegrable _ _)
    rw [hr_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      calc ∫ τ in (0 : ℝ)..s, ‖W (h.flow hH y τ) - W (h.flow hH z τ) -
            DW (h.flow hH z τ) (h.flow hH y τ - h.flow hH z τ)‖
          ≤ ∫ τ in (0 : ℝ)..s, ε * (K * ‖v‖) :=
            intervalIntegral.integral_mono_on hs.1 (hAc.norm.intervalIntegrable _ _)
              intervalIntegrable_const fun τ hτ ↦ hA τ ⟨hτ.1, hτ.2.trans hs.2⟩
        _ = s * (ε * (K * ‖v‖)) := by
            rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ ε * H * K * ‖v‖ := by
            have := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ ε * (K * ‖v‖))
            linarith
    · refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      refine intervalIntegral.integral_mono_on hs.1 (hBc.norm.intervalIntegrable _ _)
        ((continuous_const.mul hrc.norm).intervalIntegrable _ _) fun τ _ ↦ ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))
  have hrc : Continuous r := (hXc.sub hZc).sub (hJc.clm_apply continuous_const)
  have hG := le_mul_exp_integral_of_le_add_integral (u := fun s ↦ ‖r s‖) (ℓ := fun _ ↦ L)
    (a := 0) (b := H) intervalIntegrable_const (Eventually.of_forall fun _ _ ↦ h.nonneg)
    hrc.norm.continuousOn hrec t ht
  have hexpt : Real.exp (∫ _ in (0 : ℝ)..t, L) ≤ K := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h.nonneg)
  have hfin : ‖r t‖ ≤ ε * H * K * ‖v‖ * K :=
    hG.trans (mul_le_mul_of_nonneg_left hexpt (by positivity))
  have hHH : ε * H * K * ‖v‖ * K ≤ c * ‖v‖ := by
    have hH1 : H ≤ H + 1 := by linarith
    calc ε * H * K * ‖v‖ * K = c * (H / (H + 1)) * ‖v‖ := by
          simp only [ε]; field_simp
      _ ≤ c * 1 * ‖v‖ := by
          gcongr
          exact (div_le_one (by linarith)).2 hH1
      _ = c * ‖v‖ := by ring
  simpa [r, y, J] using hfin.trans hHH

/-- The Jacobian depends continuously on the initial point, uniformly in `t ∈ [0, H]`. -/
theorem C1Field.jac_uniform (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ y z : F, ‖y - z‖ < δ → ∀ t ∈ Icc (0 : ℝ) H, ‖h.jac hH y t - h.jac hH z t‖ ≤ ε := by
  set K := Real.exp (L * H)
  have hK : 0 < K := Real.exp_pos _
  set ε' := ε / ((H + 1) * K * K)
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδε⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous ε' hε'
  refine ⟨δ / K, div_pos hδ hK, fun y z hyz t ht ↦ ?_⟩
  set D : ℝ → F →L[ℝ] F := fun s ↦ h.jac hH y s - h.jac hH z s
  have hYc := h.continuous_flow hH y
  have hZc := h.continuous_flow hH z
  have hJy := h.continuous_jac hH y
  have hJz := h.continuous_jac hH z
  have hDc : Continuous D := hJy.sub hJz
  have hDWy : Continuous fun τ ↦ DW (h.flow hH y τ) := h.uniformContinuous.continuous.comp hYc
  have hDWz : Continuous fun τ ↦ DW (h.flow hH z τ) := h.uniformContinuous.continuous.comp hZc
  have hclose : ∀ s ∈ Icc (0 : ℝ) H, dist (DW (h.flow hH y s)) (DW (h.flow hH z s)) < ε' :=
    fun s hs ↦ hδε (by
      rw [dist_eq_norm]
      refine (h.norm_flow_sub_le hH y z hs).trans_lt ?_
      rw [mul_comm, ← lt_div_iff₀' hK]
      exact hyz)
  have hrec : ∀ s ∈ Icc (0 : ℝ) H, ‖D s‖ ≤ ε' * H * K + ∫ τ in (0 : ℝ)..s, L * ‖D τ‖ := by
    intro s hs
    have hA : Continuous fun τ ↦ (DW (h.flow hH y τ) - DW (h.flow hH z τ)).comp (h.jac hH y τ) :=
      (hDWy.sub hDWz).clm_comp hJy
    have hB : Continuous fun τ ↦ (DW (h.flow hH z τ)).comp (D τ) := hDWz.clm_comp hDc
    have hD_eq : D s = (∫ τ in (0 : ℝ)..s, (DW (h.flow hH y τ) - DW (h.flow hH z τ)).comp
        (h.jac hH y τ)) + ∫ τ in (0 : ℝ)..s, (DW (h.flow hH z τ)).comp (D τ) := by
      rw [← intervalIntegral.integral_add (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
      simp only [D]
      rw [h.jac_eq hH y s hs, h.jac_eq hH z s hs, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub (((hDWy.clm_comp hJy)).intervalIntegrable _ _)
          ((hDWz.clm_comp hJz).intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    rw [hD_eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      calc ∫ τ in (0 : ℝ)..s, ‖(DW (h.flow hH y τ) - DW (h.flow hH z τ)).comp (h.jac hH y τ)‖
          ≤ ∫ τ in (0 : ℝ)..s, ε' * K :=
            intervalIntegral.integral_mono_on hs.1 (hA.norm.intervalIntegrable _ _)
              intervalIntegrable_const fun τ hτ ↦ by
                have hτ' : τ ∈ Icc (0 : ℝ) H := ⟨hτ.1, hτ.2.trans hs.2⟩
                refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_
                  (h.norm_jac_le hH y hτ') (norm_nonneg _) hε'.le)
                rw [← dist_eq_norm]; exact (hclose τ hτ').le
        _ = s * (ε' * K) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        _ ≤ ε' * H * K := by
            have := mul_le_mul_of_nonneg_right hs.2 (by positivity : 0 ≤ ε' * K)
            linarith
    · refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
      exact intervalIntegral.integral_mono_on hs.1 (hB.norm.intervalIntegrable _ _)
        ((continuous_const.mul hDc.norm).intervalIntegrable _ _) fun τ _ ↦
          (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))
  have hG := le_mul_exp_integral_of_le_add_integral (u := fun s ↦ ‖D s‖) (ℓ := fun _ ↦ L)
    (a := 0) (b := H) intervalIntegrable_const (Eventually.of_forall fun _ _ ↦ h.nonneg)
    hDc.norm.continuousOn hrec t ht
  have hexpt : Real.exp (∫ _ in (0 : ℝ)..t, L) ≤ K := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ht.2 h.nonneg)
  calc ‖D t‖ ≤ ε' * H * K * K := hG.trans (mul_le_mul_of_nonneg_left hexpt (by positivity))
    _ = ε * (H / (H + 1)) := by simp only [ε']; field_simp
    _ ≤ ε * 1 := by
        gcongr
        exact (div_le_one (by linarith)).2 (by linarith)
    _ = ε := mul_one ε

/-- `(t, z) ↦ J_t(z)` is continuous on `[0, H] × F`. -/
theorem C1Field.continuousOn_jac (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) :
    ContinuousOn (fun p : ℝ × F ↦ h.jac hH p.2 p.1) (Icc 0 H ×ˢ univ) := by
  rintro ⟨t₀, z₀⟩ ⟨ht₀, -⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hjac⟩ := h.jac_uniform hH (half_pos hε)
  obtain ⟨δ', hδ', ht⟩ := Metric.continuous_iff.1 (h.continuous_jac hH z₀) t₀ (ε / 2) (half_pos hε)
  refine ⟨min δ δ', lt_min hδ hδ', fun p hp hd ↦ ?_⟩
  obtain ⟨t, z⟩ := p
  have htI : t ∈ Icc (0 : ℝ) H := hp.1
  rw [Prod.dist_eq, max_lt_iff] at hd
  calc dist (h.jac hH z t) (h.jac hH z₀ t₀)
      ≤ dist (h.jac hH z t) (h.jac hH z₀ t) + dist (h.jac hH z₀ t) (h.jac hH z₀ t₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ (ht t (hd.1.trans_le (min_le_right _ _)))
        rw [dist_eq_norm]
        exact hjac z z₀ (by rw [← dist_eq_norm]; exact hd.2.trans_le (min_le_left _ _)) t htI
    _ = ε := add_halves ε

/-- Semigroup property: `Φ_τ(Φ_s z) = Φ_{s+τ} z`, across horizons. -/
theorem C1Field.flow_add (h : C1Field W DW L) {H K : ℝ} (hH : 0 ≤ H) (hK : 0 ≤ K) (z : F) {s : ℝ}
    (hs : 0 ≤ s) (hsK : s + H ≤ K) :
    ∀ τ ∈ Icc (0 : ℝ) H, h.flow hH (h.flow hK z s) τ = h.flow hK z (s + τ) := by
  intro τ hτ
  set x := h.flow hK z s
  set γ : ℝ → F := fun u ↦ h.flow hK z (s + u)
  have hγc : Continuous γ := (h.continuous_flow hK z).comp (continuous_const.add continuous_id)
  have hWc : Continuous fun u ↦ W (h.flow hK z u) :=
    h.differentiable.continuous.comp (h.continuous_flow hK z)
  have hγ : ∀ u ∈ Icc (0 : ℝ) H, γ u = x + ∫ τ in (0 : ℝ)..u, W (γ τ) := by
    intro u hu
    have e : ∫ τ in (0 : ℝ)..u, W (h.flow hK z (s + τ)) = ∫ τ in s..s + u, W (h.flow hK z τ) := by
      simpa using intervalIntegral.integral_comp_add_left (fun τ ↦ W (h.flow hK z τ)) s (a := 0) (b := u)
    simp only [γ, x]
    rw [e, h.flow_eq hK z (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩,
      h.flow_eq hK z s ⟨hs, by linarith [hu.1, hu.2]⟩, add_assoc,
      intervalIntegral.integral_add_adjacent_intervals (hWc.intervalIntegrable _ _)
        (hWc.intervalIntegrable _ _)]
  have := (h.caratheodoryOn H).norm_sub_le hγc (h.continuous_flow hH x) hγ (h.flow_eq hH x) τ hτ
  rw [sub_self, norm_zero, zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this.symm

theorem C1Field.flow_zero (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (z : F) : h.flow hH z 0 = z := by
  rw [h.flow_eq hH z 0 ⟨le_rfl, hH⟩, intervalIntegral.integral_same, add_zero]

/-- `(t, z) ↦ Φ_t(z)` is continuous on `[0, H] × F`. -/
theorem C1Field.continuousOn_flow (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) :
    ContinuousOn (fun p : ℝ × F ↦ h.flow hH p.2 p.1) (Icc 0 H ×ˢ univ) := by
  rintro ⟨t₀, z₀⟩ -
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hK := Real.exp_pos (L * H)
  obtain ⟨δ', hδ', ht⟩ := Metric.continuous_iff.1 (h.continuous_flow hH z₀) t₀ (ε / 2) (half_pos hε)
  refine ⟨min (ε / 2 / Real.exp (L * H)) δ', lt_min (by positivity) hδ', fun p hp hd ↦ ?_⟩
  obtain ⟨t, z⟩ := p
  have htI : t ∈ Icc (0 : ℝ) H := hp.1
  rw [Prod.dist_eq, max_lt_iff] at hd
  calc dist (h.flow hH z t) (h.flow hH z₀ t₀)
      ≤ dist (h.flow hH z t) (h.flow hH z₀ t) + dist (h.flow hH z₀ t) (h.flow hH z₀ t₀) :=
        dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add_of_le_of_lt ?_ (ht t (hd.1.trans_le (min_le_right _ _)))
        rw [dist_eq_norm]
        refine (h.norm_flow_sub_le hH z z₀ htI).trans ?_
        have h2 : ‖z - z₀‖ < ε / 2 / Real.exp (L * H) := by
          rw [← dist_eq_norm]; exact hd.2.trans_le (min_le_left _ _)
        rw [lt_div_iff₀ hK] at h2
        exact h2.le
    _ = ε := add_halves ε

theorem C1Field.norm_flow_sub_self_le (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) {M : ℝ}
    (hM : ∀ y, ‖W y‖ ≤ M) (z : F) {t : ℝ} (ht : t ∈ Icc 0 H) : ‖h.flow hH z t - z‖ ≤ M * t := by
  rw [h.flow_eq hH z t ht, add_sub_cancel_left]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const fun τ _ ↦ hM _).trans ?_
  rw [sub_zero, abs_of_nonneg ht.1]

/-- The dual function `ϕ(z) = −∫_0^H ψ(Φ_τ z) dτ`, which solves `Dϕ · W = ψ − ψ ∘ Φ_H`. -/
noncomputable def C1Field.dualFun (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (ψ : F → ℝ) (z : F) : ℝ :=
  -∫ τ in (0 : ℝ)..H, ψ (h.flow hH z τ)

/-- The derivative of `C1Field.dualFun`: `−∫_0^H Dψ(Φ_τ z) ∘ J_τ(z) dτ`. -/
noncomputable def C1Field.dualDeriv (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H)
    (Dψ : F → F →L[ℝ] ℝ) (z : F) : F →L[ℝ] ℝ :=
  -∫ τ in (0 : ℝ)..H, (Dψ (h.flow hH z τ)).comp (h.jac hH z τ)

variable {ψ : F → ℝ} {Dψ : F → F →L[ℝ] ℝ} {C : ℝ}

theorem C1Field.hasFDerivAt_dualFun (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H)
    (hψ : ∀ z, HasFDerivAt ψ (Dψ z) z) (hDψ : Continuous Dψ) (hDψb : ∀ z, ‖Dψ z‖ ≤ C) (z : F) :
    HasFDerivAt (h.dualFun hH ψ) (h.dualDeriv hH Dψ z) z := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z ↦ (hψ z).continuousAt
  have hC : 0 ≤ C := (norm_nonneg _).trans (hDψb 0)
  have := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x τ ↦ ψ (h.flow hH x τ)) (F' := fun x τ ↦ (Dψ (h.flow hH x τ)).comp (h.jac hH x τ))
    (x₀ := z) (bound := fun _ ↦ C * Real.exp (L * H)) (a := 0) (b := H) Filter.univ_mem
    (Eventually.of_forall fun x ↦ (hψc.comp (h.continuous_flow hH x)).aestronglyMeasurable)
    ((hψc.comp (h.continuous_flow hH z)).intervalIntegrable _ _)
    ((hDψ.comp (h.continuous_flow hH z)).clm_comp (h.continuous_jac hH z)).aestronglyMeasurable
    (Eventually.of_forall fun τ hτ x _ ↦ by
      rw [uIoc_of_le hH] at hτ
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hDψb _)
        (h.norm_jac_le hH x (Ioc_subset_Icc_self hτ)) (norm_nonneg _) hC))
    intervalIntegrable_const
    (Eventually.of_forall fun τ hτ x _ ↦ by
      rw [uIoc_of_le hH] at hτ
      exact (hψ _).comp x (h.hasFDerivAt_flow hH x (Ioc_subset_Icc_self hτ)))
  exact this.neg

/-- The derivative of the dual function is continuous, so `ϕ` is `C¹`. -/
theorem C1Field.continuous_dualDeriv (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) (hDψ : Continuous Dψ) :
    Continuous (h.dualDeriv hH Dψ) := by
  set c : ℝ → ℝ := fun τ ↦ max 0 (min τ H)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm : ∀ τ, c τ ∈ Icc 0 H := fun τ ↦ ⟨le_max_left _ _, max_le hH (min_le_right _ _)⟩
  have hceq : ∀ τ ∈ Icc 0 H, c τ = τ := fun τ hτ ↦ by simp [c, min_eq_left hτ.2, max_eq_right hτ.1]
  set G : F → ℝ → F →L[ℝ] ℝ := fun z τ ↦ (Dψ (h.flow hH z (c τ))).comp (h.jac hH z (c τ))
  have hG : Continuous (Function.uncurry G) := by
    have hmap : Continuous fun p : F × ℝ ↦ (c p.2, p.1) := (hc.comp continuous_snd).prodMk continuous_fst
    have hmem : ∀ p : F × ℝ, (c p.2, p.1) ∈ Icc 0 H ×ˢ (univ : Set F) := fun p ↦ ⟨hcm _, trivial⟩
    have h1 := (h.continuousOn_flow hH).comp_continuous hmap hmem
    have h2 := (h.continuousOn_jac hH).comp_continuous hmap hmem
    exact (hDψ.comp h1).clm_comp h2
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
    hG 0 H).neg.congr fun z ↦ ?_
  simp only [dualDeriv]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hH] at hτ
  simp only [G, hceq τ hτ]

theorem C1Field.contDiff_dualFun (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H)
    (hψ : ∀ z, HasFDerivAt ψ (Dψ z) z) (hDψ : Continuous Dψ) (hDψb : ∀ z, ‖Dψ z‖ ≤ C) :
    ContDiff ℝ 1 (h.dualFun hH ψ) :=
  contDiff_one_iff_hasFDerivAt.2 ⟨_, h.continuous_dualDeriv hH hDψ, h.hasFDerivAt_dualFun hH hψ hDψ hDψb⟩

/-- **The dual function solves the transport equation**: `Dϕ(z) W(z) = ψ(z) − ψ(Φ_H z)`. -/
theorem C1Field.dualDeriv_apply_field (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H)
    (hψ : ∀ z, HasFDerivAt ψ (Dψ z) z) (hDψ : Continuous Dψ) (hDψb : ∀ z, ‖Dψ z‖ ≤ C) (z : F) :
    h.dualDeriv hH Dψ z (W z) = ψ z - ψ (h.flow hH z H) := by
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z ↦ (hψ z).continuousAt
  have hK : (0 : ℝ) ≤ H + 1 := by linarith
  set Φ := h.flow hK z
  have hΦc : Continuous Φ := h.continuous_flow hK z
  have hΦ0 : Φ 0 = z := h.flow_zero hK z
  set g : ℝ → ℝ := fun τ ↦ ψ (Φ τ)
  have hgc : Continuous g := hψc.comp hΦc
  have h1 : ∀ s ∈ Icc (0 : ℝ) 1, h.dualFun hH ψ (Φ s) =
      -((∫ τ in (0 : ℝ)..(s + H), g τ) - ∫ τ in (0 : ℝ)..s, g τ) := by
    intro s hs
    rw [intervalIntegral.integral_interval_sub_left (hgc.intervalIntegrable _ _)
      (hgc.intervalIntegrable _ _)]
    simp only [dualFun]
    congr 1
    have e : ∫ τ in (0 : ℝ)..H, g (s + τ) = ∫ τ in s..s + H, g τ := by
      simp
    rw [← e]
    refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
    rw [uIcc_of_le hH] at hτ
    simp only [g, Φ]
    exact congrArg ψ (h.flow_add hH hK z hs.1 (by linarith [hs.2]) τ hτ)
  have hA : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..(s + H), g τ) (g H) 0 := by
    have := (hgc.integral_hasStrictDerivAt 0 (0 + H)).hasDerivAt.comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).add_const H)
    simpa [Function.comp_def] using this
  have hB : HasDerivAt (fun s ↦ ∫ τ in (0 : ℝ)..s, g τ) (g 0) 0 :=
    (hgc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have hR := ((hA.sub hB).neg.hasDerivWithinAt (s := Icc (0 : ℝ) 1)).congr
    (fun s hs ↦ h1 s hs) (h1 0 ⟨le_rfl, zero_le_one⟩)
  have hWc : Continuous fun τ ↦ W (Φ τ) := h.differentiable.continuous.comp hΦc
  have hΦd : HasDerivWithinAt Φ (W z) (Icc 0 1) 0 := by
    have := ((hWc.integral_hasStrictDerivAt 0 0).hasDerivAt.const_add z).hasDerivWithinAt
      (s := Icc (0 : ℝ) 1)
    rw [hΦ0] at this
    exact this.congr (fun s hs ↦ h.flow_eq hK z s ⟨hs.1, by linarith [hs.2]⟩)
      (h.flow_eq hK z 0 ⟨le_rfl, hK⟩)
  have hL := (hΦ0 ▸ h.hasFDerivAt_dualFun hH hψ hDψ hDψb z : HasFDerivAt (h.dualFun hH ψ)
    (h.dualDeriv hH Dψ z) (Φ 0)).comp_hasDerivWithinAt (0 : ℝ) hΦd
  have hU := uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩
  rw [hU.eq_deriv _ hL hR]
  have hH' : Φ H = h.flow hH z H := by
    have := h.flow_add hH hK z le_rfl (by linarith) H ⟨hH, le_rfl⟩
    rw [h.flow_zero, zero_add] at this
    exact this.symm
  simp only [g, hΦ0, hH']
  ring

/-- Compact support of the dual function for a bounded field. -/
theorem C1Field.dualFun_eq_zero (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) {R M : ℝ}
    (hψ : ∀ y, R < ‖y‖ → ψ y = 0) (hM : ∀ y, ‖W y‖ ≤ M) {z : F} (hz : R + M * H < ‖z‖) :
    h.dualFun hH ψ z = 0 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  simp only [dualFun, neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans (by simp)
  rw [uIcc_of_le hH] at hτ
  refine hψ _ ?_
  have h1 := h.norm_flow_sub_self_le hH hM z hτ
  have h2 : M * τ ≤ M * H := mul_le_mul_of_nonneg_left hτ.2 hM0
  have h3 := norm_sub_norm_le z (h.flow hH z τ)
  rw [norm_sub_rev] at h3
  linarith

theorem C1Field.hasCompactSupport_dualFun (h : C1Field W DW L) {H : ℝ} (hH : 0 ≤ H) {R M : ℝ}
    (hψ : ∀ y, R < ‖y‖ → ψ y = 0) (hM : ∀ y, ‖W y‖ ≤ M) : HasCompactSupport (h.dualFun hH ψ) :=
  HasCompactSupport.intro' (isCompact_closedBall (0 : F) (R + M * H)) isClosed_closedBall
    fun z hz ↦ h.dualFun_eq_zero hH hψ hM (by simpa using hz)

end FlowDiff

section TimeDependent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {w : ℝ → E → E} {DW : E × ℝ → (E × ℝ) →L[ℝ] (E × ℝ)} {L : ℝ}
  {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → (E × ℝ) →L[ℝ] ℝ} {C : ℝ}

/-- The time component of the space–time flow of `(x, τ) ↦ (w_τ(x), 1)` moves at unit speed. -/
theorem C1Field.flow_snd (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L) {H : ℝ}
    (hH : 0 ≤ H) (z : E × ℝ) {s : ℝ} (hs : s ∈ Icc 0 H) : (h.flow hH z s).2 = z.2 + s := by
  have hc : Continuous fun τ ↦ (w (h.flow hH z τ).2 (h.flow hH z τ).1, (1 : ℝ)) :=
    h.differentiable.continuous.comp (h.continuous_flow hH z)
  rw [h.flow_eq hH z s hs, Prod.snd_add]
  congr 1
  have := (ContinuousLinearMap.snd ℝ E ℝ).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 s)
  simp only [ContinuousLinearMap.coe_snd'] at this
  rw [← this]
  simp

/-- **AGS Remark 8.1.5** for smooth fields and `ϕ_T = 0`: if `ψ` vanishes at times `≥ T` and
`t + H ≥ T`, the dual function `ϕ(x, t) = −∫_t^T ψ(X_s(x, t), s) ds` satisfies
`∂_t ϕ + ⟨w_t, ∇ϕ⟩ = ψ` at `(x, t)`, written as `Dϕ(x, t)(w_t(x), 1) = ψ(x, t)`. -/
theorem C1Field.dualDeriv_apply_timeField (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L)
    {H T : ℝ} (hH : 0 ≤ H) (hψ : ∀ z, HasFDerivAt ψ (Dψ z) z) (hDψ : Continuous Dψ)
    (hDψb : ∀ z, ‖Dψ z‖ ≤ C) (hψT : ∀ y : E × ℝ, T ≤ y.2 → ψ y = 0) {x : E} {t : ℝ}
    (htH : T ≤ t + H) : h.dualDeriv hH Dψ (x, t) (w t x, 1) = ψ (x, t) := by
  have := h.dualDeriv_apply_field hH hψ hDψ hDψb (x, t)
  have h0 : ψ (h.flow hH (x, t) H) = 0 := hψT _ (by rw [h.flow_snd hH _ ⟨hH, le_rfl⟩]; exact htH)
  rw [h0, sub_zero] at this
  exact this

/-- The terminal condition `ϕ(·, t) = 0` for `t ≥ T`. -/
theorem C1Field.dualFun_eq_zero_of_le (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L)
    {H T : ℝ} (hH : 0 ≤ H) (hψT : ∀ y : E × ℝ, T ≤ y.2 → ψ y = 0) {x : E} {t : ℝ} (ht : T ≤ t) :
    h.dualFun hH ψ (x, t) = 0 := by
  simp only [C1Field.dualFun, neg_eq_zero]
  refine (intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun τ hτ ↦ ?_).trans (by simp)
  rw [uIcc_of_le hH] at hτ
  exact hψT _ (by rw [h.flow_snd hH _ hτ]; linarith [hτ.1])

end TimeDependent

end GradientFlows
