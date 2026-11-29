module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.OneFunction
public import EVIPaper.Sec4.Slopes

/-! codex. The printed exponential density in Example 4.5(b). -/

@[expose] public section

namespace EVIPaper.Sec4.ExpSqrtExample

open Filter Set Sec2
open scoped Topology

/-- The density in Example 4.5(b). -/
noncomputable def density (c : ℝ) : ℝ := Real.sqrt c * (Real.exp (-Real.sqrt c) - 1)

private noncomputable def decay (s : ℝ) : ℝ := Real.exp (-s)
private noncomputable def profile (s : ℝ) : ℝ := decay s - 1

private theorem decay_deriv (s : ℝ) : HasDerivAt decay (-decay s) s := by
  change HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-s)) s
  simpa using ((hasDerivAt_id s).neg.exp)

private theorem profile_deriv (s : ℝ) : HasDerivAt profile (-decay s) s :=
  (decay_deriv s).sub_const 1

private theorem profile_deriv₂ (s : ℝ) : HasDerivAt (fun t ↦ -decay t) (decay s) s := by
  change HasDerivAt (-decay) (decay s) s
  simpa only [neg_neg] using (decay_deriv s).neg

/-- The transform of the printed density is the exponential profile on the open half-line. -/
theorem density_sq_div {s : ℝ} (hs : 0 < s) : density (s ^ 2) / s = Real.exp (-s) - 1 := by
  rw [density, Real.sqrt_sq hs.le, mul_div_cancel_left₀ _ hs.ne']

/-- The one-sided derivative limits of the printed profile at zero and infinity. -/
theorem profile_endpoints :
    Tendsto (deriv (fun s : ℝ ↦ Real.exp (-s) - 1)) (𝓝[>] 0) (𝓝 (-1)) ∧
    Tendsto (deriv (fun s : ℝ ↦ Real.exp (-s) - 1)) atTop (𝓝 0) := by
  have heq : deriv (fun s : ℝ ↦ Real.exp (-s) - 1) = fun s ↦ -Real.exp (-s) :=
    funext fun s ↦ (profile_deriv s).deriv
  rw [heq]
  constructor
  · have hc : Continuous (fun s : ℝ ↦ -Real.exp (-s)) := by fun_prop
    simpa using (hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi 0)
  · simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg

private theorem pressure_nonneg (s : ℝ) : 0 ≤ s * (-decay s) - profile s := by
  have h : (s + 1) * decay s ≤ 1 := by
    rw [decay, Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact Real.add_one_le_exp s
  unfold profile
  linarith

private theorem density_eq {c : ℝ} (hc : 0 < c) : Eof 2 profile c = density c := by
  simpa [density, profile, decay, root, Real.sqrt_eq_rpow] using Eof_eq_pow (n := 2) (by decide) profile hc

/-- Convexity extends to zero by continuity of the printed density. -/
theorem isEnergyDensity_density : IsEnergyDensity density := by
  have hcont : Continuous density := by unfold density; fun_prop
  refine ⟨?_, by simp [density], hcont.continuousAt.continuousWithinAt⟩
  apply convexOn_of_hasDerivWithinAt2_nonneg (f' := E1of 2 profile (fun t ↦ -decay t))
    (f'' := E2of 2 profile (fun t ↦ -decay t) decay) (convex_Ici 0) hcont.continuousOn
  · intro c hc
    rw [interior_Ici] at hc
    apply HasDerivAt.hasDerivWithinAt
    apply (hasDerivAt_Eof (by norm_num : (2 : ℝ) ≠ 0) (fun s _ ↦ profile_deriv s) hc).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hc] with x hx using (density_eq hx).symm
  · intro c hc
    rw [interior_Ici] at hc
    exact (hasDerivAt_E1of (by norm_num : (2 : ℝ) ≠ 0)
      (fun s _ ↦ profile_deriv s) (fun s _ ↦ profile_deriv₂ s) hc).hasDerivWithinAt
  · intro c hc
    rw [interior_Ici] at hc
    have hs := root_pos (d := 2) hc
    unfold E2of
    exact div_nonneg (add_nonneg (div_nonneg (mul_nonneg (by norm_num) (pressure_nonneg _)) hs.le)
      (mul_nonneg hs.le (Real.exp_pos _).le)) (mul_nonneg (sq_nonneg _) (mem_Ioi.mp hc).le)

/-- The dimension-two scalar condition at rate −2. -/
theorem lmsCondition_density : LMSCondition 2 (-2) density := by
  apply lmsCondition_congr_density _ (fun _ hc ↦ density_eq hc)
  apply ex_d2 (fun s _ ↦ profile_deriv s) (fun s _ ↦ profile_deriv₂ s)
    (fun s _ ↦ pressure_nonneg s) (fun s _ ↦ (Real.exp_pos _).le)
  intro s hs
  have h : decay s ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)
  linarith

private theorem density_div {c : ℝ} (hc : 0 < c) :
    density c / c = profile (Real.sqrt c) / Real.sqrt c := by
  unfold density profile decay
  rw [div_eq_div_iff hc.ne' (Real.sqrt_pos.mpr hc).ne']
  linear_combination (Real.exp (-Real.sqrt c) - 1) * Real.mul_self_sqrt hc.le

/-- The lower slope is finite, allowing an unbounded domain. -/
theorem slopeZero_density : slopeZero density = ((-1 : ℝ) : EReal) := by
  apply slopeZero_eq_of_tendsto isEnergyDensity_density
  have hG : HasDerivAt profile (-1) 0 := by simpa [decay] using profile_deriv 0
  have hs : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    · filter_upwards [self_mem_nhdsWithin] with c hc using (Real.sqrt_pos.mpr hc).ne'
  apply (hG.tendsto_slope.comp hs).congr'
  filter_upwards [self_mem_nhdsWithin] with c hc
  rw [Function.comp_apply, slope_def_field, show profile 0 = 0 by simp [profile, decay], sub_zero, sub_zero]
  exact (density_div hc).symm

/-- The recession slope vanishes. -/
theorem slopeInf_density : slopeInf density = ((0 : ℝ) : EReal) := by
  apply slopeInf_eq_of_tendsto isEnergyDensity_density
  have h := (Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr Real.tendsto_sqrt_atTop)).sub_const 1
  have hlim := h.mul (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
  rw [mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  simpa [profile, decay, Function.comp_def, div_eq_mul_inv] using (density_div hc).symm

end EVIPaper.Sec4.ExpSqrtExample
