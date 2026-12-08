module

public import CurvatureSign.Transport.ProperWassersteinCompactness
public import CurvatureSign.Transport.DiffuseTaylorEnergy
public import CurvatureSign.GraphCones.Split
public import EVIPaper.Sec2.MS.Error
public import MetricFlows.Limit

/-!
# Full-space EVI₀ flow, exact steps, and uniform O(√τ) rate for the diffuse Taylor energy

For any globally Lipschitz potential `V` carrying a global `EVI₀` flow `S` on a complete
separable metric space `Y`, pushing measures along `S` yields an `EVI₀` curve for the
mean potential `m(μ) = ∫ V dμ` on all of `Wasserstein Y 2`. Inverting the strictly
increasing nonlinear clock `t(s) = ∫_0^s 1 / potentialRate (m (v u)) du` produces the
unique global `EVI₀` flow of `potentialTransform (m μ)` on `Wasserstein Y 2`.

Applied to `TaylorPotential.energy` on the tetrahedral cone `E.Cone` (whose base `EVI₀`
flow comes from `FiniteMetricLink.generation`), together with `ProperWassersteinCompactness`
and Muratori–Savaré's finite-slope error estimate (`EVIPaper.Sec2.prelim_eq_MSslope`), we
obtain exact-step existence for every `A` and `τ > 0`, global `EVI₀` generation, and the
uniform error bound `(√(τ(T + τ)) + τ) · (3/2) Lip(φ)`.

Author: antigravity
-/

@[expose] public section

namespace CurvatureSign.Transport

open Set Real Filter MeasureTheory TopologicalSpace Topology GradientFlows
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec5 EVIPaper.PhysicalCone GraphCone MetricFlows
open scoped NNReal

section LipschitzSlope

theorem metricSlope_le_of_lipschitz {X : Type*} [MetricSpace X] {K : ℝ≥0} {f : X → ℝ}
    (hf : LipschitzWith K f) (x : X) :
    metricSlope (fun y ↦ (f y : EReal)) x ≤ ((K : ℝ) : EReal) := by
  rw [metricSlope_eq_of_mem_dom (φ := fun y ↦ (f y : EReal)) (EReal.coe_lt_top _)]
  refine max_le (EReal.coe_nonneg.mpr K.2) ?_
  apply Filter.limsup_le_of_le (by isBoundedDefault)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hd : 0 < dist x y := dist_pos.mpr (Ne.symm hy)
  have h1 : f x - f y ≤ (K : ℝ) * dist x y := by
    have h := hf.dist_le_mul x y
    rw [Real.dist_eq] at h
    exact (le_abs_self _).trans h
  have h2 : max (f x - f y) 0 / dist x y ≤ (K : ℝ) := by
    rw [div_le_iff₀ hd]
    exact max_le h1 (mul_nonneg K.2 hd.le)
  have hmax : max ((f x : EReal) - (f y : EReal)) 0 = ((max (f x - f y) 0 : ℝ) : EReal) := by
    rw [← EReal.coe_sub, ← EReal.coe_zero]
    exact (EReal.coe_strictMono.monotone.map_max).symm
  have hcoe : max ((f x : EReal) - (f y : EReal)) 0 / ((dist x y : ℝ) : EReal) =
      ((max (f x - f y) 0 / dist x y : ℝ) : EReal) := by
    rw [hmax, EReal.coe_div]
  rw [hcoe, EReal.coe_le_coe_iff]
  exact h2

end LipschitzSlope

section BaseFlowPushforward

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace Y] [CompleteSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
/-- Speed bound of an `EVI₀` flow for a globally `K`-Lipschitz potential. -/
theorem eviFlow_dist_le_lipschitz {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (x : Y) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hle : s₁ ≤ s₂) :
    dist (S s₂ x) (S s₁ x) ≤ (K : ℝ) * (s₂ - s₁) := by
  have h0 : StartsAt (fun t ↦ S t x) (S 0 x) := by
    rw [hS.map_zero x (mem_univ x)]
    exact hS.startsAt x (mem_univ x)
  have hslope : metricSlope (fun y ↦ (V y : EReal)) (S 0 x) ≤ ((K : ℝ) : EReal) := by
    rw [hS.map_zero x (mem_univ x)]
    exact metricSlope_le_of_lipschitz hV x
  have h := (hS.solution x (mem_univ x)).dist_le_of_slope (fun _ ↦ EReal.coe_ne_bot _) le_rfl
    h0 (EReal.coe_lt_top _) hslope hs₁ hle
  rw [neg_zero, zero_mul, Real.exp_zero, mul_one, mul_comm] at h
  exact h

omit [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
/-- Joint continuity of `(t, x) ↦ S (max 0 t) x` for a contractive Lipschitz-speed `EVI₀` flow. -/
theorem eviFlow_continuous_prod {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S) :
    Continuous (fun p : ℝ × Y ↦ S (max 0 p.1) p.2) := by
  rw [Metric.continuous_iff]
  intro p ε hε
  let δ := ε / (2 * ((K : ℝ) + 1))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun q hq ↦ ?_⟩
  have hq1 : |q.1 - p.1| < δ := by
    have h := (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
    rwa [Real.dist_eq] at h
  have hq2 : dist q.2 p.2 < δ := (le_max_right (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq
  have ht_diff : |max 0 q.1 - max 0 p.1| ≤ |q.1 - p.1| := by
    rw [max_comm 0 q.1, max_comm 0 p.1]
    exact abs_max_sub_max_le_abs q.1 p.1 0
  have h1 : dist (S (max 0 q.1) q.2) (S (max 0 q.1) p.2) ≤ dist q.2 p.2 := by
    have h := evi_flow_contraction hS (mem_univ q.2) (mem_univ p.2) (le_max_left 0 q.1)
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using h
  have h2 : dist (S (max 0 q.1) p.2) (S (max 0 p.1) p.2) ≤ (K : ℝ) * |max 0 q.1 - max 0 p.1| := by
    rcases le_total (max 0 p.1) (max 0 q.1) with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact eviFlow_dist_le_lipschitz hV hS p.2 (le_max_left 0 p.1) hle
    · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]
      exact eviFlow_dist_le_lipschitz hV hS p.2 (le_max_left 0 q.1) hle
  have htri := dist_triangle (S (max 0 q.1) q.2) (S (max 0 q.1) p.2) (S (max 0 p.1) p.2)
  have hK : (K : ℝ) * |max 0 q.1 - max 0 p.1| ≤ (K : ℝ) * δ :=
    mul_le_mul_of_nonneg_left (ht_diff.trans hq1.le) K.2
  have hsum : dist q.2 p.2 + (K : ℝ) * δ < ((K : ℝ) + 1) * δ := by nlinarith only [hq2]
  have hmul : ((K : ℝ) + 1) * δ = ε / 2 := by
    dsimp only [δ]; field_simp [show (K : ℝ) + 1 ≠ 0 by positivity]
  linarith only [htri, h1, h2, hK, hsum, hmul, hε]

/-- Pushforward of a quadratic law along the base `EVI₀` flow (clamped at `t = 0`). -/
noncomputable def pushforwardFlow {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (μ₀ : Wasserstein Y 2) (s : ℝ) : Wasserstein Y 2 := by
  have hmeas : Measurable (fun x : Y ↦ S (max 0 s) x) :=
    ((eviFlow_continuous_prod hV hS).comp (continuous_const (y := s) |>.prodMk continuous_id)).measurable
  refine ⟨μ₀.toProbabilityMeasure.map (fun x : Y ↦ S (max 0 s) x), ?_⟩
  obtain ⟨o⟩ := μ₀.toProbabilityMeasure.nonempty
  have hmap_id : μ₀.toProbabilityMeasure.map id = μ₀.toProbabilityMeasure :=
    Subtype.ext (by simp [ProbabilityMeasure.toMeasure_map])
  have I₀ := integrable_mapped_radius μ₀.toProbabilityMeasure measurable_id
    (hmap_id.symm ▸ μ₀.hasFiniteMoment) o
  apply hasFiniteMoment_of_mapped_radius μ₀.toProbabilityMeasure hmeas o
  apply ((I₀.const_mul 2).add (integrable_const (2 * ((K : ℝ) * max 0 s) ^ 2))).mono'
    ((hmeas.dist measurable_const).pow_const (2 : ℕ)).aestronglyMeasurable
  filter_upwards with x
  have hmove : dist (S (max 0 s) x) x ≤ (K : ℝ) * max 0 s := by
    have h := eviFlow_dist_le_lipschitz hV hS x le_rfl (le_max_left 0 s)
    simpa only [hS.map_zero x (mem_univ x), sub_zero] using h
  have htri : dist (S (max 0 s) x) o ≤ dist x o + (K : ℝ) * max 0 s := by
    linarith only [dist_triangle (S (max 0 s) x) x o, hmove]
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_sq, id_eq]
  nlinarith only [sq_nonneg (dist x o - (K : ℝ) * max 0 s), pow_le_pow_left₀ dist_nonneg htri 2]

theorem pushforwardFlow_zero {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (μ₀ : Wasserstein Y 2) : pushforwardFlow hV hS μ₀ 0 = μ₀ := by
  apply Wasserstein.ext'
  apply Subtype.ext
  change (μ₀.toProbabilityMeasure : Measure Y).map (fun x : Y ↦ S (max 0 0) x) = μ₀.toProbabilityMeasure
  rw [max_self]
  have hid : (fun x : Y ↦ S 0 x) = id := funext fun x ↦ hS.map_zero x (mem_univ x)
  rw [hid, Measure.map_id]

theorem pushforwardFlow_lipschitz {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (μ₀ : Wasserstein Y 2) : LipschitzWith K (pushforwardFlow hV hS μ₀) := by
  apply LipschitzWith.of_dist_le_mul
  intro s₁ s₂
  have hcont (s : ℝ) : Continuous (fun x : Y ↦ S (max 0 s) x) :=
    (eviFlow_continuous_prod hV hS).comp (continuous_const (y := s) |>.prodMk continuous_id)
  have hle : dist (pushforwardFlow hV hS μ₀ s₁) (pushforwardFlow hV hS μ₀ s₂) ^ 2 ≤
      ((K : ℝ) * dist s₁ s₂) ^ 2 := by
    have h1 := wasserstein_sq_le_particle_cost μ₀.toProbabilityMeasure
      (hcont s₁).measurable (hcont s₂).measurable
      (μ := pushforwardFlow hV hS μ₀ s₁) (ν := pushforwardFlow hV hS μ₀ s₂) rfl rfl
    have hpt (x : Y) : dist (S (max 0 s₁) x) (S (max 0 s₂) x) ^ 2 ≤ ((K : ℝ) * dist s₁ s₂) ^ 2 := by
      apply pow_le_pow_left₀ dist_nonneg
      have ht : |max 0 s₁ - max 0 s₂| ≤ dist s₁ s₂ := by
        rw [Real.dist_eq, max_comm 0 s₁, max_comm 0 s₂]
        exact abs_max_sub_max_le_abs s₁ s₂ 0
      have hmove : dist (S (max 0 s₁) x) (S (max 0 s₂) x) ≤ (K : ℝ) * |max 0 s₁ - max 0 s₂| := by
        rcases le_total (max 0 s₂) (max 0 s₁) with hle' | hle'
        · rw [abs_of_nonneg (sub_nonneg.mpr hle')]
          exact eviFlow_dist_le_lipschitz hV hS x (le_max_left 0 s₂) hle'
        · rw [dist_comm, abs_of_nonpos (sub_nonpos.mpr hle'), neg_sub]
          exact eviFlow_dist_le_lipschitz hV hS x (le_max_left 0 s₁) hle'
      exact hmove.trans (mul_le_mul_of_nonneg_left ht K.2)
    have hint : Integrable (fun x : Y ↦ dist (S (max 0 s₁) x) (S (max 0 s₂) x) ^ 2)
        (μ₀.toProbabilityMeasure : Measure Y) :=
      integrable_mapped_distance μ₀.toProbabilityMeasure (hcont s₁).measurable (hcont s₂).measurable
        (pushforwardFlow hV hS μ₀ s₁).hasFiniteMoment (pushforwardFlow hV hS μ₀ s₂).hasFiniteMoment
    refine h1.trans ((integral_mono hint (integrable_const _) hpt).trans_eq ?_)
    simp only [integral_const, probReal_univ, one_smul]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg K.2 dist_nonneg)).mp hle

omit [MeasurableSpace Y] [BorelSpace Y] [SeparableSpace Y] [CompleteSpace Y] in
private theorem base_evi_from_zero {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (x w : Y) {h : ℝ} (hh : 0 < h) :
    1 / 2 * dist (S h x) w ^ 2 - 1 / 2 * dist x w ^ 2 + ∫ r in (0 : ℝ)..h, V (S (max 0 r) x) ≤
      h * V w := by
  have hg_cont : Continuous (fun r : ℝ ↦ V (S (max 0 r) x)) :=
    hV.continuous.comp ((eviFlow_continuous_prod hV hS).comp (continuous_id.prodMk continuous_const))
  have hLHS : Tendsto (fun ε : ℝ ↦
      1 / 2 * dist (S h x) w ^ 2 - 1 / 2 * dist (S ε x) w ^ 2 + ∫ r in ε..h, V (S (max 0 r) x))
      (𝓝[>] (0 : ℝ))
      (𝓝 (1 / 2 * dist (S h x) w ^ 2 - 1 / 2 * dist x w ^ 2 + ∫ r in (0 : ℝ)..h, V (S (max 0 r) x))) := by
    have h1 : Tendsto (fun ε : ℝ ↦ 1 / 2 * dist (S ε x) w ^ 2) (𝓝[>] 0) (𝓝 (1 / 2 * dist x w ^ 2)) :=
      (((hS.startsAt x (mem_univ x)).dist tendsto_const_nhds).pow 2).const_mul (1 / 2)
    have h2 : Tendsto (fun ε : ℝ ↦ ∫ r in ε..h, V (S (max 0 r) x)) (𝓝[>] 0)
        (𝓝 (∫ r in (0 : ℝ)..h, V (S (max 0 r) x))) := by
      have hc : Continuous (fun ε : ℝ ↦ ∫ r in ε..h, V (S (max 0 r) x)) := by
        have h' : Continuous (fun ε : ℝ ↦ ∫ r in h..ε, V (S (max 0 r) x)) :=
          intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) h
        have hneg : (fun ε : ℝ ↦ ∫ r in ε..h, V (S (max 0 r) x)) =
            fun ε : ℝ ↦ -(∫ r in h..ε, V (S (max 0 r) x)) :=
          funext fun ε ↦ intervalIntegral.integral_symm h ε
        rw [hneg]
        exact h'.neg
      exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (tendsto_const_nhds.sub h1).add h2
  have hRHS : Tendsto (fun ε : ℝ ↦ (h - ε) * V w) (𝓝[>] 0) (𝓝 (h * V w)) := by
    have hc : Continuous (fun ε : ℝ ↦ (h - ε) * V w) := by fun_prop
    simpa only [sub_zero] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto hLHS hRHS ?_
  filter_upwards [Ioo_mem_nhdsGT hh] with ε hε
  have hevi := (hS.solution x (mem_univ x)).evi w (EReal.coe_lt_top _) ε h hε.1 hε.2
  simp only [EVIInequality, zero_div, zero_mul, add_zero, EReal.toReal_coe] at hevi
  have hcongr : ∫ r in ε..h, V (S (max 0 r) x) = ∫ r in ε..h, V (S r x) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hε.2.le] at hr
    dsimp only
    rw [max_eq_right (hε.1.le.trans hr.1)]
  rwa [hcongr]

/-- Pushing measures along the base `EVI₀` flow yields an `EVI₀` solution for `meanPotential V`. -/
theorem pushforwardFlow_evi {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (μ₀ : Wasserstein Y 2) :
    IsEVISolution (fun ν ↦ (meanPotential V ν : EReal)) 0 (pushforwardFlow hV hS μ₀) := by
  let v := pushforwardFlow hV hS μ₀
  have hv_cont : Continuous v := (pushforwardFlow_lipschitz hV hS μ₀).continuous
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, hv_cont.continuousOn, fun s t _ _ ↦ ?_, ?_, fun _ _ ↦ EReal.coe_lt_top _⟩
  · exact ((meanPotential_lipschitz hV).continuous.comp hv_cont).intervalIntegrable s t
  · intro σ _ s₁ s₂ hs₁ hlt
    simp only [EVIInequality, zero_div, zero_mul, add_zero, EReal.toReal_coe]
    let h := s₂ - s₁
    have hh : 0 < h := sub_pos.mpr hlt
    have radon := (inferInstance : Fact (RadonSpace Y)).out
    obtain ⟨plan, opt⟩ := exists_mem_optimalPlans radon radon
      (continuous_distPowCost (X := Y) 2).lowerSemicontinuous
      (v s₁).toProbabilityMeasure σ.toProbabilityMeasure
    have marg1 : plan.map Prod.fst = (v s₁).toProbabilityMeasure := Subtype.ext opt.1.1
    have marg2 : plan.map Prod.snd = σ.toProbabilityMeasure := Subtype.ext opt.1.2
    -- Pushing v s₁ by S r gives v (r + s₁) for r ≥ 0
    have hsemi (r : ℝ) (hr : 0 ≤ r) :
        plan.map (fun p : Y × Y ↦ S (max 0 r) p.1) = (v (r + s₁)).toProbabilityMeasure := by
      have hSr_meas : Measurable (fun x : Y ↦ S (max 0 r) x) :=
        ((eviFlow_continuous_prod hV hS).comp (continuous_const (y := r) |>.prodMk continuous_id)).measurable
      have hSs₁_meas : Measurable (fun x : Y ↦ S (max 0 s₁) x) :=
        ((eviFlow_continuous_prod hV hS).comp (continuous_const (y := s₁) |>.prodMk continuous_id)).measurable
      apply Subtype.ext
      change (plan.toMeasure.map ((fun x : Y ↦ S (max 0 r) x) ∘ Prod.fst)) =
        (μ₀.toProbabilityMeasure : Measure Y).map (fun x : Y ↦ S (max 0 (r + s₁)) x)
      rw [← Measure.map_map hSr_meas measurable_fst, show plan.toMeasure.map Prod.fst = (v s₁).toProbabilityMeasure.toMeasure from opt.1.1]
      change ((μ₀.toProbabilityMeasure : Measure Y).map (fun x : Y ↦ S (max 0 s₁) x)).map (fun x : Y ↦ S (max 0 r) x) = _
      rw [Measure.map_map hSr_meas hSs₁_meas]
      congr 1
      funext x
      simp only [Function.comp_def, max_eq_right hr, max_eq_right hs₁.le, max_eq_right (add_nonneg hr hs₁.le)]
      exact (hS.semigroup r s₁ hr hs₁.le x (mem_univ x)).symm
    have hsemi_h : plan.map (fun p : Y × Y ↦ S h p.1) = (v s₂).toProbabilityMeasure := by
      have h' := hsemi h hh.le
      simpa only [max_eq_right hh.le, h, sub_add_cancel] using h'
    have hSh_meas : Measurable (fun p : Y × Y ↦ S h p.1) := by
      have hc : Continuous (fun p : Y × Y ↦ S (max 0 h) p.1) :=
        (eviFlow_continuous_prod hV hS).comp (continuous_const.prodMk continuous_fst)
      simpa only [max_eq_right hh.le] using hc.measurable
    have hdist2 : dist (v s₂) σ ^ 2 ≤ ∫ p, dist (S h p.1) p.2 ^ 2 ∂plan.toMeasure :=
      wasserstein_sq_le_particle_cost plan hSh_meas measurable_snd hsemi_h marg2
    have hdist1 : dist (v s₁) σ ^ 2 = ∫ p, dist p.1 p.2 ^ 2 ∂plan.toMeasure :=
      ((optimal_iff_coupling_cost_eq opt.1).mp opt).symm
    obtain ⟨Iσ, eσ⟩ := mapped_meanPotential hV plan measurable_snd marg2
    have hC1 := integrable_mapped_distance plan measurable_fst measurable_snd
      (marg1.symm ▸ (v s₁).hasFiniteMoment) (marg2.symm ▸ σ.hasFiniteMoment)
    have hC2 := integrable_mapped_distance plan hSh_meas measurable_snd
      (hsemi_h.symm ▸ (v s₂).hasFiniteMoment) (marg2.symm ▸ σ.hasFiniteMoment)
    -- Fubini on plan × (volume.restrict (Ioc 0 h))
    let F (p : Y × Y) (r : ℝ) : ℝ := V (S (max 0 r) p.1)
    have hF_cont : Continuous (Function.uncurry F) :=
      hV.continuous.comp ((eviFlow_continuous_prod hV hS).comp
        (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))
    have hF_int : Integrable (Function.uncurry F) (plan.toMeasure.prod (volume.restrict (Ioc 0 h))) := by
      obtain ⟨o⟩ := μ₀.toProbabilityMeasure.nonempty
      have hrad := integrable_mapped_radius plan measurable_fst (marg1.symm ▸ (v s₁).hasFiniteMoment) o
      have hdist_int : Integrable (fun p : Y × Y ↦ dist p.1 o) plan.toMeasure := by
        apply ((hrad.add (integrable_const 1))).mono'
          (measurable_fst.dist measurable_const).aestronglyMeasurable
        filter_upwards with p
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
        nlinarith only [sq_nonneg (dist p.1 o - 1)]
      have hB : Integrable (fun q : (Y × Y) × ℝ ↦ |V o| + (K : ℝ) * (dist q.1.1 o + (K : ℝ) * h))
          (plan.toMeasure.prod (volume.restrict (Ioc 0 h))) := by
        have h1 : Integrable (fun p : Y × Y ↦ |V o| + (K : ℝ) * (dist p.1 o + (K : ℝ) * h)) plan.toMeasure :=
          (integrable_const _).add ((hdist_int.add (integrable_const _)).const_mul _)
        exact h1.comp_fst _
      apply hB.mono' hF_cont.measurable.aestronglyMeasurable
      have hmem : ∀ᵐ q ∂(plan.toMeasure.prod (volume.restrict (Ioc 0 h))), q.2 ∈ Ioc 0 h :=
        Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hmem] with q hq
      change ‖V (S (max 0 q.2) q.1.1)‖ ≤ _
      rw [Real.norm_eq_abs]
      have h1 : |V (S (max 0 q.2) q.1.1) - V o| ≤ (K : ℝ) * dist (S (max 0 q.2) q.1.1) o := by
        simpa only [Real.dist_eq] using hV.dist_le_mul (S (max 0 q.2) q.1.1) o
      have hmove : dist (S (max 0 q.2) q.1.1) q.1.1 ≤ (K : ℝ) * h := by
        have hm := eviFlow_dist_le_lipschitz hV hS q.1.1 le_rfl (le_max_left 0 q.2)
        rw [hS.map_zero q.1.1 (mem_univ _), sub_zero] at hm
        have hq_eq : max 0 q.2 = q.2 := max_eq_right hq.1.le
        rw [hq_eq] at hm ⊢
        exact hm.trans (mul_le_mul_of_nonneg_left hq.2 K.2)
      have htri := dist_triangle (S (max 0 q.2) q.1.1) q.1.1 o
      have hV_abs : |V (S (max 0 q.2) q.1.1)| ≤ |V o| + |V (S (max 0 q.2) q.1.1) - V o| := by
        have := abs_sub_abs_le_abs_sub (V (S (max 0 q.2) q.1.1)) (V o)
        linarith only [this]
      nlinarith only [hV_abs, h1, hmove, htri, K.2]
    have hfubini : ∫ p, (∫ r in (0 : ℝ)..h, F p r) ∂plan.toMeasure =
        ∫ r in (0 : ℝ)..h, (∫ p, F p r ∂plan.toMeasure) := by
      simp_rw [intervalIntegral.integral_of_le hh.le]
      exact MeasureTheory.integral_integral_swap hF_int
    have hinner (r : ℝ) (hr : r ∈ Ioc 0 h) :
        ∫ p, F p r ∂plan.toMeasure = meanPotential V (v (r + s₁)) := by
      have hSr_meas : Measurable (fun p : Y × Y ↦ S (max 0 r) p.1) :=
        ((eviFlow_continuous_prod hV hS).comp (continuous_const.prodMk continuous_fst)).measurable
      exact (mapped_meanPotential hV plan hSr_meas (hsemi r hr.1.le)).2
    have htime_int : ∫ p, (∫ r in (0 : ℝ)..h, F p r) ∂plan.toMeasure =
        ∫ u in s₁..s₂, meanPotential V (v u) := by
      rw [hfubini]
      have hcongr : ∫ r in (0 : ℝ)..h, (∫ p, F p r ∂plan.toMeasure) =
          ∫ r in (0 : ℝ)..h, meanPotential V (v (r + s₁)) := by
        rw [intervalIntegral.integral_of_le hh.le, intervalIntegral.integral_of_le hh.le]
        exact setIntegral_congr_fun measurableSet_Ioc hinner
      rw [hcongr, intervalIntegral.integral_comp_add_right (fun u ↦ meanPotential V (v u)) s₁]
      simp only [zero_add, h, sub_add_cancel]
    have hF_p_int : Integrable (fun p : Y × Y ↦ ∫ r in (0 : ℝ)..h, F p r) plan.toMeasure := by
      simp_rw [intervalIntegral.integral_of_le hh.le]
      exact hF_int.integral_prod_left
    have hdiff_int : Integrable (fun p : Y × Y ↦ 1 / 2 * dist (S h p.1) p.2 ^ 2 - 1 / 2 * dist p.1 p.2 ^ 2) plan.toMeasure :=
      (hC2.const_mul (1 / 2)).sub (hC1.const_mul (1 / 2))
    have hmono : ∫ p, (1 / 2 * dist (S h p.1) p.2 ^ 2 - 1 / 2 * dist p.1 p.2 ^ 2 +
          ∫ r in (0 : ℝ)..h, F p r) ∂plan.toMeasure ≤ ∫ p, h * V p.2 ∂plan.toMeasure :=
      integral_mono (hdiff_int.add hF_p_int)
        (Iσ.const_mul h) (fun p ↦ base_evi_from_zero hV hS p.1 p.2 hh)
    rw [integral_add hdiff_int hF_p_int,
      integral_sub (hC2.const_mul (1 / 2)) (hC1.const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, integral_const_mul, eσ, htime_int, ← hdist1] at hmono
    dsimp only [h] at hmono
    linarith only [hmono, hdist2]

end BaseFlowPushforward

section ClockInversion

variable {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SeparableSpace Y] [CompleteSpace Y]

/-- Nonlinear clock `t(s) = ∫_0^s 1 / f'(m(v u)) du`. -/
noncomputable def nonlinearClock (m : ℝ → ℝ) (s : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..s, (potentialRate (m r))⁻¹

private theorem nonlinearClock_hasDerivAt {m : ℝ → ℝ} (hm : Continuous m) (s : ℝ) :
    HasDerivAt (nonlinearClock m) (potentialRate (m s))⁻¹ s := by
  have hcont : Continuous (fun r : ℝ ↦ (potentialRate (m r))⁻¹) := by
    have hr : Continuous potentialRate :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialRate x).continuousAt
    exact (hr.comp hm).inv₀ fun r ↦ by
      dsimp only [Function.comp_def]; linarith only [(potentialRate_bounds (m r)).1]
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt

private theorem nonlinearClock_strictMono {m : ℝ → ℝ} (hm : Continuous m) :
    StrictMono (nonlinearClock m) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(nonlinearClock_hasDerivAt hm s).deriv]
  exact inv_pos.mpr (by linarith only [(potentialRate_bounds (m s)).1])

private theorem nonlinearClock_biLipschitz {m : ℝ → ℝ} (hm : Continuous m) {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) :
    (2 / 3) * (s₂ - s₁) ≤ nonlinearClock m s₂ - nonlinearClock m s₁ := by
  have hcont : Continuous (fun r : ℝ ↦ (potentialRate (m r))⁻¹) := by
    have hr : Continuous potentialRate :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialRate x).continuousAt
    exact (hr.comp hm).inv₀ fun r ↦ by
      dsimp only [Function.comp_def]; linarith only [(potentialRate_bounds (m r)).1]
  have hsub : nonlinearClock m s₂ - nonlinearClock m s₁ = ∫ r in s₁..s₂, (potentialRate (m r))⁻¹ := by
    unfold nonlinearClock
    linarith only [intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont.intervalIntegrable 0 s₁) (hcont.intervalIntegrable s₁ s₂)]
  rw [hsub]
  have hlo (r : ℝ) : (2 / 3 : ℝ) ≤ (potentialRate (m r))⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) (by linarith only [(potentialRate_bounds (m r)).1])]
    linarith only [(potentialRate_bounds (m r)).2]
  have h := intervalIntegral.integral_mono_on (μ := volume) hle
    (continuous_const.intervalIntegrable s₁ s₂)
    (hcont.intervalIntegrable s₁ s₂) (fun r _ ↦ hlo r)
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  exact h

private theorem nonlinearClock_bijective {m : ℝ → ℝ} (hm : Continuous m) :
    Function.Bijective (nonlinearClock m) := by
  refine ⟨(nonlinearClock_strictMono hm).injective, fun t ↦ ?_⟩
  have hcont : Continuous (nonlinearClock m) :=
    continuous_iff_continuousAt.mpr fun s ↦ (nonlinearClock_hasDerivAt hm s).continuousAt
  have h0 : nonlinearClock m 0 = 0 := intervalIntegral.integral_same
  let B := (3 / 2) * (|t| + 1)
  have hB : 0 ≤ B := by positivity
  have hlo : nonlinearClock m (-B) ≤ t := by
    have h := nonlinearClock_biLipschitz hm (show -B ≤ 0 by linarith only [hB])
    rw [h0] at h
    dsimp only [B] at h
    linarith only [h, neg_abs_le t]
  have hhi : t ≤ nonlinearClock m B := by
    have h := nonlinearClock_biLipschitz hm hB
    rw [h0] at h
    dsimp only [B] at h
    linarith only [h, le_abs_self t]
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc (show -B ≤ B by linarith only [hB])
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨s, hs⟩

/-- Inverse nonlinear clock `s(t)` satisfying `nonlinearClock m (invNonlinearClock m t) = t`. -/
noncomputable def invNonlinearClock (m : ℝ → ℝ) : ℝ → ℝ :=
  Function.invFun (nonlinearClock m)

private theorem invNonlinearClock_spec {m : ℝ → ℝ} (hm : Continuous m) :
    (∀ t, nonlinearClock m (invNonlinearClock m t) = t) ∧
    (∀ s, invNonlinearClock m (nonlinearClock m s) = s) ∧
    invNonlinearClock m 0 = 0 ∧
    StrictMono (invNonlinearClock m) ∧
    Continuous (invNonlinearClock m) ∧
    (∀ t, HasDerivAt (invNonlinearClock m) (potentialRate (m (invNonlinearClock m t))) t) := by
  have hbij := nonlinearClock_bijective hm
  have hright (t : ℝ) : nonlinearClock m (invNonlinearClock m t) = t :=
    Function.rightInverse_invFun hbij.2 t
  have hleft (s : ℝ) : invNonlinearClock m (nonlinearClock m s) = s :=
    Function.leftInverse_invFun hbij.1 s
  have h0 : invNonlinearClock m 0 = 0 := by
    have hc0 : nonlinearClock m 0 = 0 := intervalIntegral.integral_same
    calc invNonlinearClock m 0 = invNonlinearClock m (nonlinearClock m 0) := by rw [hc0]
      _ = 0 := hleft 0
  have hmono : StrictMono (invNonlinearClock m) := by
    intro t₁ t₂ hlt
    by_contra! hle
    have h := (nonlinearClock_strictMono hm).monotone hle
    rw [hright t₁, hright t₂] at h
    exact hlt.not_ge h
  have hlip : LipschitzWith (3 / 2 : ℝ≥0) (invNonlinearClock m) := by
    apply LipschitzWith.of_dist_le_mul
    intro t₁ t₂
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total t₁ t₂ with hle | hle
    · have hs : invNonlinearClock m t₁ ≤ invNonlinearClock m t₂ := hmono.monotone hle
      have h := nonlinearClock_biLipschitz hm hs
      rw [hright t₁, hright t₂] at h
      rw [abs_of_nonpos (sub_nonpos.mpr hs), abs_of_nonpos (sub_nonpos.mpr hle)]
      norm_num at *
      linarith only [h]
    · have hs : invNonlinearClock m t₂ ≤ invNonlinearClock m t₁ := hmono.monotone hle
      have h := nonlinearClock_biLipschitz hm hs
      rw [hright t₁, hright t₂] at h
      rw [abs_of_nonneg (sub_nonneg.mpr hs), abs_of_nonneg (sub_nonneg.mpr hle)]
      norm_num at *
      linarith only [h]
  have hderiv (t : ℝ) : HasDerivAt (invNonlinearClock m) (potentialRate (m (invNonlinearClock m t))) t := by
    let s := invNonlinearClock m t
    have hrate_pos : 0 < potentialRate (m s) := by linarith only [(potentialRate_bounds (m s)).1]
    have hd_clock := (hasDerivAt_iff_tendsto_slope.mp (nonlinearClock_hasDerivAt hm s))
    have htend : Tendsto (invNonlinearClock m) (𝓝[≠] t) (𝓝[≠] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨hlip.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      intro heq
      apply hx
      have := congrArg (nonlinearClock m) heq
      rwa [hright x, hright t] at this
    have hcomp := (hd_clock.comp htend).inv₀ (inv_ne_zero hrate_pos.ne')
    rw [inv_inv] at hcomp
    rw [hasDerivAt_iff_tendsto_slope]
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp only [Function.comp_def, slope_def_field, s, hright x, hright t, inv_div]
  exact ⟨hright, hleft, h0, hmono, hlip.continuous, hderiv⟩

/-- Inverting the nonlinear clock turns the pushforward `EVI₀` curve for `meanPotential V`
into an `EVI₀` solution for `potentialTransform (meanPotential V ·)`. -/
theorem clock_inverted_evi {K : ℝ≥0} {V : Y → ℝ} (hV : LipschitzWith K V)
    {S : ℝ → Y → Y} (hS : IsEVIFlow (fun y ↦ (V y : EReal)) 0 univ S)
    (μ₀ : Wasserstein Y 2) :
    let v := pushforwardFlow hV hS μ₀
    let μ := fun t ↦ v (invNonlinearClock (fun r ↦ meanPotential V (v r)) t)
    IsEVISolution (fun ν ↦ (potentialTransform (meanPotential V ν) : EReal)) 0 μ ∧
    StartsAt μ μ₀ := by
  intro v μ
  let m (r : ℝ) : ℝ := meanPotential V (v r)
  have hv_cont : Continuous v := (pushforwardFlow_lipschitz hV hS μ₀).continuous
  have hm_cont : Continuous m := (meanPotential_lipschitz hV).continuous.comp hv_cont
  obtain ⟨_, _, hinv0, hinv_mono, hinv_cont, hinv_deriv⟩ := invNonlinearClock_spec hm_cont
  have hμ_cont : Continuous μ := hv_cont.comp hinv_cont
  have hμ0 : μ 0 = μ₀ := by
    change v (invNonlinearClock m 0) = μ₀
    rw [hinv0]
    exact pushforwardFlow_zero hV hS μ₀
  have hstarts : StartsAt μ μ₀ := by
    rw [← hμ0]
    exact hμ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  refine ⟨?_, hstarts⟩
  refine ⟨fun _ _ ↦ EReal.coe_lt_top _, hμ_cont.continuousOn, fun t₁ t₂ _ _ ↦ ?_, ?_,
    fun _ _ ↦ EReal.coe_lt_top _⟩
  · exact ((potentialTransform_lipschitz.comp (meanPotential_lipschitz hV)).continuous.comp
      hμ_cont).intervalIntegrable t₁ t₂
  · intro σ _ t₁ t₂ ht₁ hlt
    simp only [EVIInequality, zero_div, zero_mul, add_zero, EReal.toReal_coe]
    let s₁ := invNonlinearClock m t₁
    let s₂ := invNonlinearClock m t₂
    have hs₁ : 0 < s₁ := by rw [← hinv0]; exact hinv_mono ht₁
    have hslt : s₁ < s₂ := hinv_mono hlt
    have hevi := (pushforwardFlow_evi hV hS μ₀).evi σ (EReal.coe_lt_top _) s₁ s₂ hs₁ hslt
    simp only [EVIInequality, zero_div, zero_mul, add_zero, EReal.toReal_coe] at hevi
    have hcov : ∫ r in t₁..t₂, (meanPotential V σ - m (invNonlinearClock m r)) *
          potentialRate (m (invNonlinearClock m r)) =
        ∫ u in s₁..s₂, (meanPotential V σ - m u) := by
      have hf'_cont : Continuous (fun r : ℝ ↦ potentialRate (m (invNonlinearClock m r))) :=
        (continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialRate x).continuousAt).comp
          (hm_cont.comp hinv_cont)
      have hg_cont : Continuous (fun u : ℝ ↦ meanPotential V σ - m u) :=
        continuous_const.sub hm_cont
      have h := intervalIntegral.integral_comp_mul_deriv
        (f := invNonlinearClock m)
        (f' := fun r ↦ potentialRate (m (invNonlinearClock m r)))
        (g := fun u ↦ meanPotential V σ - m u)
        (a := t₁) (b := t₂)
        (fun r _ ↦ hinv_deriv r)
        hf'_cont.continuousOn
        hg_cont
      simpa only [Function.comp_def, mul_comm] using h
    have htan : ∫ r in t₁..t₂, (meanPotential V σ - m (invNonlinearClock m r)) *
          potentialRate (m (invNonlinearClock m r)) ≤
        ∫ r in t₁..t₂, (potentialTransform (meanPotential V σ) -
          potentialTransform (m (invNonlinearClock m r))) := by
      have hf1 : Continuous (fun r : ℝ ↦ (meanPotential V σ - m (invNonlinearClock m r)) *
          potentialRate (m (invNonlinearClock m r))) :=
        (continuous_const.sub (hm_cont.comp hinv_cont)).mul
          ((continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_potentialRate x).continuousAt).comp
            (hm_cont.comp hinv_cont))
      have hf2 : Continuous (fun r : ℝ ↦ potentialTransform (meanPotential V σ) -
          potentialTransform (m (invNonlinearClock m r))) :=
        continuous_const.sub (potentialTransform_lipschitz.continuous.comp (hm_cont.comp hinv_cont))
      apply intervalIntegral.integral_mono_on hlt.le (hf1.intervalIntegrable t₁ t₂)
        (hf2.intervalIntegrable t₁ t₂)
      intro r _
      simpa only [mul_comm] using potentialTransform_tangent (m (invNonlinearClock m r)) (meanPotential V σ)
    have hsplit1 : ∫ u in s₁..s₂, (meanPotential V σ - m u) =
        (s₂ - s₁) * meanPotential V σ - ∫ u in s₁..s₂, m u := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const (hm_cont.intervalIntegrable s₁ s₂),
        intervalIntegral.integral_const, smul_eq_mul]
    have hsplit2 : ∫ r in t₁..t₂, (potentialTransform (meanPotential V σ) -
          potentialTransform (m (invNonlinearClock m r))) =
        (t₂ - t₁) * potentialTransform (meanPotential V σ) -
          ∫ r in t₁..t₂, potentialTransform (m (invNonlinearClock m r)) := by
      have hcomp_int : IntervalIntegrable (fun r ↦ potentialTransform (m (invNonlinearClock m r))) volume t₁ t₂ :=
        (potentialTransform_lipschitz.continuous.comp (hm_cont.comp hinv_cont)).intervalIntegrable t₁ t₂
      rw [intervalIntegral.integral_sub intervalIntegrable_const hcomp_int,
        intervalIntegral.integral_const, smul_eq_mul]
    rw [hcov, hsplit1, hsplit2] at htan
    change 1 / 2 * dist (v s₂) σ ^ 2 - 1 / 2 * dist (v s₁) σ ^ 2 +
        ∫ r in t₁..t₂, potentialTransform (m (invNonlinearClock m r)) ≤
      (t₂ - t₁) * potentialTransform (meanPotential V σ)
    linarith only [hevi, htan]

/-- Global `EVI₀` semigroup assembled from per-datum `EVI₀` trajectories. -/
theorem eviFlow_of_forall_evi {X : Type*} [MetricSpace X] {φ : X → EReal}
    (hsol : ∀ x : X, ∃ u : ℝ → X, IsEVISolution φ 0 u ∧ StartsAt u x) :
    ∃ Φ : ℝ → X → X, IsEVIFlow φ 0 univ Φ ∧
      ∀ x : X, ∀ v : ℝ → X, IsEVISolution φ 0 v → StartsAt v x →
        EqOn v (fun t ↦ Φ t x) (Ioi 0) := by
  choose U hU using hsol
  let Φ (t : ℝ) (x : X) : X := if 0 < t then U x t else x
  have hΦ_pos (t : ℝ) (ht : 0 < t) (x : X) : Φ t x = U x t := ite_eq_left ht
  have hΦ_zero (x : X) : Φ 0 x = x := ite_eq_right (lt_irrefl 0)
  have hflow : IsEVIFlow φ 0 univ Φ := by
    refine ⟨fun _ _ _ _ ↦ mem_univ _, fun x _ ↦ hΦ_zero x, ?_, ?_, ?_, ?_⟩
    · intro s t hs ht x _
      rcases eq_or_lt_of_le hs with rfl | hs'
      · rw [zero_add, hΦ_zero]
      rcases eq_or_lt_of_le ht with rfl | ht'
      · rw [add_zero, hΦ_zero]
      rw [hΦ_pos (s + t) (by linarith only [hs', ht']), hΦ_pos t ht', hΦ_pos s hs']
      exact evi_unique ((hU x).1.shift ht'.le) (hU (U x t)).1
        ((hU x).1.startsAt_shift ht') (hU (U x t)).2 hs'
    · intro t ht
      rcases eq_or_lt_of_le ht with rfl | ht'
      · exact continuousOn_id.congr fun x _ ↦ hΦ_zero x
      · have hlip : LipschitzWith 1 (Φ t) := by
          apply LipschitzWith.of_dist_le_mul
          intro x y
          rw [hΦ_pos t ht', hΦ_pos t ht', NNReal.coe_one, one_mul]
          have h := evi_contraction_of_startsAt (hU x).1 (hU y).1 (hU x).2 (hU y).2 ht'
          simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using h
        exact hlip.continuous.continuousOn
    · intro x _
      exact (hU x).1.congr fun t ht ↦ hΦ_pos t ht x
    · intro x _
      refine (hU x).2.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hΦ_pos t ht x).symm
  refine ⟨Φ, hflow, fun x v hv hst t ht ↦ ?_⟩
  dsimp only
  rw [hΦ_pos t ht]
  exact evi_unique hv (hU x).1 hst (hU x).2 ht

end ClockInversion

section DiffuseTaylorFullFlow

variable (E : TaylorPotential)

/-- Base `EVI₀` flow of `E.energy` on the full tetrahedral cone `E.Cone`. -/
theorem exists_taylorPotential_base_flow :
    ∃ S : ℝ → E.Cone → E.Cone, IsEVIFlow (fun y ↦ (E.energy y : EReal)) 0 univ S := by
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  have hshort : ∀ i, (E.G.finiteMetricLink.edge i).length < π := fun _ ↦ E.lt_pi
  have hconv : MSConvex (fun y ↦ (E.energy y : EReal)) 0 := by
    intro x _ y _
    obtain ⟨γ, hγ⟩ := E.G.finiteMetricLink.cone_geodesic.exists_geodesic x y
    refine ⟨γ, hγ, ?_⟩
    have hc := E.energy_convex_on_chord hγ.1
    intro _ _ t ht
    have h := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, zero_div, zero_mul, sub_zero,
      EReal.toReal_coe] at h ⊢
    exact EReal.coe_le_coe_iff.mpr h
  have hdom_univ : dom (fun y : E.Cone ↦ (E.energy y : EReal)) = univ := by
    ext y; simp [dom]
  obtain ⟨S, hM⟩ := E.G.finiteMetricLink.generation hshort (fun _ ↦ EReal.coe_ne_bot _)
    ⟨apex, EReal.coe_lt_top _⟩ (EReal.continuous_coe_iff.mpr hK.continuous).lowerSemicontinuous hconv
  have hcl : closure (dom (fun y : E.Cone ↦ (E.energy y : EReal))) = univ := by
    rw [hdom_univ, closure_univ]
  exact ⟨S, hcl ▸ hM.flow.1⟩

/-- Exact proximal step existence for `diffuseTaylorEnergy E` for every `A` and every `τ > 0`. -/
theorem diffuseTaylorEnergy_exists_step (A : Wasserstein E.Cone 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ X : Wasserstein E.Cone 2,
      IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A X := by
  obtain ⟨K, hK⟩ := exists_taylorPotential_lipschitz E
  exact exists_isMMStep_of_lipschitz_mean hK potentialTransform_lipschitz A hτ

/-- Exact minimizing movement schemes exist for `diffuseTaylorEnergy E` for every
initial law `μ₀` and every step size `τ > 0`. -/
theorem diffuseTaylorEnergy_exists_scheme (μ₀ : Wasserstein E.Cone 2) {τ : ℝ} (hτ : 0 < τ) :
    ∃ U : ℕ → Wasserstein E.Cone 2,
      U 0 = μ₀ ∧ IsMMScheme (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ U := by
  have hstep (A : Wasserstein E.Cone 2) :
      ∃ X : Wasserstein E.Cone 2, IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A X :=
    diffuseTaylorEnergy_exists_step E A hτ
  choose next hnext using hstep
  let U : ℕ → Wasserstein E.Cone 2 := Nat.rec μ₀ (fun _ prev ↦ next prev)
  exact ⟨U, rfl, ⟨EReal.coe_lt_top _, fun n ↦ hnext (U n)⟩⟩

/-- Weak geodesic `0`-convexity of `diffuseTaylorEnergy E` on `Wasserstein E.Cone 2`. -/
theorem diffuseTaylorEnergy_weaklyGeodesicallyConvex :
    WeaklyGeodesicallyConvex (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) 0 := by
  let _ : GeodesicSpace E.Cone := E.G.finiteMetricLink.cone_geodesic
  have _ : GeodesicSpace (Wasserstein E.Cone 2) := wasserstein_geodesicSpace_of_proper
  have hconv := (diffuseTaylorEnergy_properties E).2.2
  intro μ _ ν _
  obtain ⟨γ, hγ⟩ := GeodesicSpace.exists_geodesic μ ν
  refine ⟨γ, hγ, ?_⟩
  have hc := hconv γ hγ.1
  intro s hs t ht _ _ θ hθ
  have h := hc.2 hs ht (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  simp only [smul_eq_mul, zero_div, zero_mul, sub_zero, EReal.toReal_coe] at h ⊢
  exact EReal.coe_le_coe_iff.mpr h

/-- **Full-space `EVI₀` flow, exact steps, and uniform `O(√τ)` rate for `diffuseTaylorEnergy E`**
(Proposition `p:diffuse`, Section `s:diffuse`).

On the entire quadratic Wasserstein space `Wasserstein E.Cone 2`:
1. Exact proximal steps and uniform-step exact minimizing movement schemes exist for every
   initial measure `A` and every `τ > 0`.
2. There is a unique global `EVI₀` flow `Φ : ℝ → Wasserstein E.Cone 2 → Wasserstein E.Cone 2`
   of `diffuseTaylorEnergy E` (contractive on all of `Wasserstein E.Cone 2`).
3. For every Lipschitz constant `K` of `E.energy`, every initial law `μ₀`, every `τ > 0`,
   every exact scheme `U` with `U 0 = μ₀`, every `T ≥ 0`, and every `t ∈ [0, T]`,
   `dist (Φ t μ₀) (piecewiseConstant τ U t) ≤ (√(τ (T + τ)) + τ) * (3 / 2 * K)`. -/
theorem diffuseTaylor_full_space_flow :
    (∀ A : Wasserstein E.Cone 2, ∀ τ > 0,
      ∃ X : Wasserstein E.Cone 2, IsMMStep (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ A X) ∧
    (∀ μ₀ : Wasserstein E.Cone 2, ∀ τ > 0,
      ∃ U : ℕ → Wasserstein E.Cone 2, U 0 = μ₀ ∧
        IsMMScheme (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ U) ∧
    ∃ Φ : ℝ → Wasserstein E.Cone 2 → Wasserstein E.Cone 2,
      IsEVIFlow (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) 0 univ Φ ∧
      (∀ μ₀ : Wasserstein E.Cone 2, ∀ v : ℝ → Wasserstein E.Cone 2,
        IsEVISolution (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) 0 v → StartsAt v μ₀ →
        EqOn v (fun t ↦ Φ t μ₀) (Ioi 0)) ∧
      (∀ {K : ℝ≥0}, LipschitzWith K E.energy →
        ∀ (μ₀ : Wasserstein E.Cone 2) {τ : ℝ}, 0 < τ →
          ∀ {U : ℕ → Wasserstein E.Cone 2},
            IsMMScheme (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) τ U → U 0 = μ₀ →
            ∀ {T t : ℝ}, t ∈ Icc 0 T →
              dist (Φ t μ₀) (piecewiseConstant τ U t) ≤
                (Real.sqrt (τ * (T + τ)) + τ) * ((3 / 2 : ℝ) * (K : ℝ))) := by
  obtain ⟨S, hS⟩ := exists_taylorPotential_base_flow E
  obtain ⟨K₀, hK₀⟩ := exists_taylorPotential_lipschitz E
  obtain ⟨Φ, hΦ, huniq⟩ := eviFlow_of_forall_evi fun μ₀ ↦
    ⟨_, (clock_inverted_evi hK₀ hS μ₀).1, (clock_inverted_evi hK₀ hS μ₀).2⟩
  refine ⟨fun A τ hτ ↦ diffuseTaylorEnergy_exists_step E A hτ,
    fun μ₀ τ hτ ↦ diffuseTaylorEnergy_exists_scheme E μ₀ hτ,
    Φ, hΦ, huniq, ?_⟩
  intro K hK μ₀ τ hτ U hU hU0 T t ht
  have hElip : LipschitzWith ((3 / 2 : ℝ≥0) * K) (diffuseTaylorEnergy E) :=
    potentialTransform_lipschitz.comp (meanPotential_lipschitz hK)
  have hlsc : LowerSemicontinuous (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) :=
    (EReal.continuous_coe_iff.mpr hElip.continuous).lowerSemicontinuous
  have hslope_le : metricSlope (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) (U 0) ≤
      ((((3 / 2 : ℝ≥0) * K : ℝ≥0) : ℝ) : EReal) :=
    metricSlope_le_of_lipschitz hElip (U 0)
  have hfin : metricSlope (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) (U 0) < ⊤ :=
    hslope_le.trans_lt (EReal.coe_lt_top _)
  have hslope_real : (metricSlope (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) (U 0)).toReal ≤
      (3 / 2 : ℝ) * (K : ℝ) := by
    have h := EReal.toReal_le_toReal hslope_le (metricSlope_nonneg _ _ |>.trans_lt' (EReal.bot_lt_coe 0) |>.ne')
      (EReal.coe_ne_top _)
    simpa only [EReal.toReal_coe, NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat] using h
  have herr := prelim_eq_MSslope (fun _ ↦ EReal.coe_ne_bot _) hlsc le_rfl
    (diffuseTaylorEnergy_weaklyGeodesicallyConvex E) hΦ (subset_univ _) hτ
    (by norm_num) hU hfin (mem_univ μ₀) ht.1
  rw [hU0, dist_self, mul_zero, zero_add] at herr
  rw [mul_zero, zero_mul, Real.exp_zero, mul_one] at herr
  rw [hU0] at hslope_real
  let tτ := (⌈t / τ⌉₊ : ℝ) * τ
  have hround : tτ < t + τ := ceil_div_mul_lt hτ ht.1
  have htτ_le : tτ ≤ T + τ := by linarith only [hround, ht.2]
  have hfac : Real.sqrt (τ * tτ) + (tτ - t) ≤ Real.sqrt (τ * (T + τ)) + τ := by
    have h1 : Real.sqrt (τ * tτ) ≤ Real.sqrt (τ * (T + τ)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left htτ_le hτ.le)
    linarith only [h1, hround]
  have hnn1 : 0 ≤ Real.sqrt (τ * tτ) + (tτ - t) := by
    have hle : t ≤ tτ := by
      have : t / τ ≤ (⌈t / τ⌉₊ : ℝ) := Nat.le_ceil (t / τ)
      exact (div_le_iff₀ hτ).mp this
    linarith only [Real.sqrt_nonneg (τ * tτ), hle]
  have hnn2 : 0 ≤ (metricSlope (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) μ₀).toReal :=
    EReal.toReal_nonneg (metricSlope_nonneg _ _)
  calc dist (Φ t μ₀) (piecewiseConstant τ U t)
      ≤ (Real.sqrt (τ * tτ) + (tτ - t)) *
          (metricSlope (fun μ ↦ (diffuseTaylorEnergy E μ : EReal)) μ₀).toReal := herr
    _ ≤ (Real.sqrt (τ * (T + τ)) + τ) * ((3 / 2 : ℝ) * (K : ℝ)) :=
        mul_le_mul hfac hslope_real hnn2 (by positivity)

end DiffuseTaylorFullFlow

end CurvatureSign.Transport
