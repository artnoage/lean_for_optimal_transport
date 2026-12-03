module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch8.ContinuityEquation
public import GradientFlows.Ch8.Caratheodory

/-!
# AGS Lemma 8.1.6: transport along characteristics solves the continuity equation

* `odeFlow v a T x t`: the characteristic from `x` at time `a`, on `[a, T]`, clamped outside `[a, T]`, and `x`
  when there is none; `odeDomain v a T` is the set of initial points with a characteristic on `[a, T]`.
  Under (8.1.8): `odeDomain` is open (`isOpen_odeDomain`), the flow is continuous on it
  (`continuousOn_odeFlow`), measurable in `x` and jointly measurable in `(t, x)`.
* `LocCaratheodoryOn.integral_along_odeFlow_eq_zero`: `∫_a^T (∂_t φ + ⟨v, ∇φ⟩)(X_t(x), t) dt = 0`.
* `transportLaw v a T μ₀ t = (X_t)_# μ₀`; `continuous_transportLaw`: narrowly continuous in `t`;
  `isContinuityEq_transportLaw`: **Lemma 8.1.6**, `μ_t` solves the continuity equation in `X × (a, T)` when
  `μ₀`-a.e. point has a characteristic on `[a, T]` (the book's (8.1.14)) and `∫_a^T ∫ |v_t| dμ_t dt < ∞`.
  `X` is any separable real Hilbert space; the book states it in `ℝᵈ`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

section OdeFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {v : ℝ → E → E} {a b T : ℝ}

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem LocCaratheodoryOn.intervalIntegrable_comp (h : LocCaratheodoryOn v a b) (hab : a ≤ b)
    {γ : ℝ → E} (hγ : Continuous γ) {s t : ℝ} (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ b) :
    IntervalIntegrable (fun τ ↦ v τ (γ τ)) MeasureTheory.volume s t := by
  obtain ⟨R, hR⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hγ.continuousOn
  obtain ⟨m, ℓ, hm, -, hb⟩ := h.bound R
  have hm' : IntervalIntegrable m MeasureTheory.volume s t := hm.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le hab]; exact Icc_subset_Icc hs ht)
  refine hm'.mono_fun' (h.measurable.comp (measurable_id.prodMk hγ.measurable)).aestronglyMeasurable ?_
  rw [uIoc_of_le hst, EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  refine Eventually.of_forall fun τ hτ ↦ ?_
  have hτ' : τ ∈ Icc a b := ⟨hs.trans hτ.1.le, hτ.2.trans ht⟩
  exact ((hb τ hτ').2 (γ τ) (mem_closedBall_zero_iff.2 (hR τ hτ'))).1

/-- The initial points with a solution on `[a, T]`. -/
def odeDomain (v : ℝ → E → E) (a T : ℝ) : Set E := {x | ∃ γ, IsODESolOn v a T x γ}

open Classical in
/-- **The flow of characteristics** from time `a`: the solution `X_t(x)` on `[a, T]`, constant outside
`[a, T]`, and `x` itself when there is no solution on `[a, T]`. -/
noncomputable def odeFlow (v : ℝ → E → E) (a T : ℝ) (x : E) (t : ℝ) : E :=
  if h : ∃ γ, IsODESolOn v a T x γ then h.choose (max a (min t T)) else x

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_odeFlow (x : E) : Continuous (odeFlow v a T x) := by
  unfold odeFlow
  split_ifs with h
  · exact h.choose_spec.1.comp (continuous_const.max (continuous_id.min continuous_const))
  · exact continuous_const

omit [CompleteSpace E] in
/-- On `[a, T]` the flow is every solution. -/
theorem LocCaratheodoryOn.odeFlow_eq (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b) {x : E}
    {γ : ℝ → E} (hγ : IsODESolOn v a T x γ) {t : ℝ} (ht : t ∈ Icc a T) : odeFlow v a T x t = γ t := by
  have hx : ∃ γ, IsODESolOn v a T x γ := ⟨γ, hγ⟩
  unfold odeFlow
  rw [dite_eq_left_of_eq_true (eq_true hx), min_eq_left ht.2, max_eq_right ht.1]
  exact h.unique hT hx.choose_spec hγ t ht

omit [CompleteSpace E] in
theorem LocCaratheodoryOn.isODESolOn_odeFlow (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b)
    {x : E} (hx : x ∈ odeDomain v a T) : IsODESolOn v a T x (odeFlow v a T x) := by
  obtain ⟨γ, hγ⟩ := hx
  refine ⟨continuous_odeFlow x, fun u hu ↦ ?_⟩
  rw [h.odeFlow_eq hT hγ hu, hγ.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr fun τ hτ ↦ ?_
  rw [uIcc_of_le hu.1] at hτ
  simp only [h.odeFlow_eq hT hγ ⟨hτ.1, hτ.2.trans hu.2⟩]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem odeFlow_of_notMem {x : E} (hx : x ∉ odeDomain v a T) (t : ℝ) :
    odeFlow v a T x t = x := by
  unfold odeFlow
  split_ifs with h'
  · exact absurd h' hx
  · rfl

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
/-- The flow only depends on the clamped time `max a (min t T)`. -/
theorem odeFlow_clamp (haT : a ≤ T) (x : E) (t : ℝ) :
    odeFlow v a T x (max a (min t T)) = odeFlow v a T x t := by
  have hc : max a (min (max a (min t T)) T) = max a (min t T) := by
    rw [min_eq_left (max_le haT (min_le_right _ _)), max_eq_right (le_max_left _ _)]
  unfold odeFlow
  split_ifs with h'
  · rw [hc]
  · rfl

theorem LocCaratheodoryOn.isOpen_odeDomain (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b) :
    IsOpen (odeDomain v a T) := by
  rw [Metric.isOpen_iff]
  rintro x ⟨γ, hγ⟩
  obtain ⟨δ, hδ, L, -, hnear⟩ := h.exists_nhds_sol hT hγ
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  obtain ⟨η, hη, -⟩ := hnear y (by rwa [Metric.mem_ball, dist_eq_norm] at hy)
  exact ⟨η, hη⟩

/-- The flow is continuous in the initial point on the open set `odeDomain`. -/
theorem LocCaratheodoryOn.continuousOn_odeFlow (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b)
    (t : ℝ) : ContinuousOn (fun x ↦ odeFlow v a T x t) (odeDomain v a T) := by
  intro x hx
  obtain ⟨γ, hγ⟩ := hx
  obtain ⟨δ, hδ, L, hL, hnear⟩ := h.exists_nhds_sol hT hγ
  have ht' : max a (min t T) ∈ Icc a T := ⟨le_max_left _ _, max_le hT.1 (min_le_right _ _)⟩
  have hclamp : ∀ (y : E), y ∈ odeDomain v a T →
      odeFlow v a T y t = odeFlow v a T y (max a (min t T)) := fun y _ ↦
    (odeFlow_clamp hT.1 y t).symm
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ (self_mem_nhdsWithin)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨min δ (ε / (2 * L)), lt_min hδ (by positivity), fun y hy hyx ↦ ?_⟩
  rw [dist_eq_norm] at hyx
  obtain ⟨η, hη, hηγ⟩ := hnear y (hyx.trans_le (min_le_left _ _))
  rw [dist_eq_norm, hclamp y hy, hclamp x ⟨γ, hγ⟩, h.odeFlow_eq hT hη ht', h.odeFlow_eq hT hγ ht']
  calc ‖η _ - γ _‖ ≤ L * ‖y - x‖ := hηγ _ ht'
    _ ≤ L * (ε / (2 * L)) := mul_le_mul_of_nonneg_left (hyx.le.trans (min_le_right _ _)) hL.le
    _ < ε := by field_simp; linarith

theorem LocCaratheodoryOn.measurable_odeFlow (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b)
    (t : ℝ) : Measurable fun x ↦ odeFlow v a T x t := by
  classical
  have hpw : (odeDomain v a T).piecewise (fun x ↦ odeFlow v a T x t) id =
      fun x ↦ odeFlow v a T x t := by
    funext x
    by_cases hx : x ∈ odeDomain v a T
    · simp [hx]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, id]
      exact (odeFlow_of_notMem hx t).symm
  rw [← hpw]
  exact (h.continuousOn_odeFlow hT t).measurable_piecewise continuous_id.continuousOn
    (h.isOpen_odeDomain hT).measurableSet

theorem LocCaratheodoryOn.measurable_odeFlow_uncurry (h : LocCaratheodoryOn v a b)
    (hT : T ∈ Icc a b) : Measurable fun z : ℝ × E ↦ odeFlow v a T z.2 z.1 :=
  measurable_uncurry_of_continuous_of_measurable (u := fun t x ↦ odeFlow v a T x t)
    (fun x ↦ continuous_odeFlow x) (h.measurable_odeFlow hT)

end OdeFlow

section Transport

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable {v : ℝ → X → X} {a b T : ℝ}

/-- Along one characteristic, `∫_a^T (∂_t φ + ⟨v_t, ∇φ⟩)(X_t(x), t) dt = 0` for `φ ∈ Cyl(X × (a, T))`. -/
theorem LocCaratheodoryOn.integral_along_odeFlow_eq_zero (h : LocCaratheodoryOn v a b)
    (hT : T ∈ Icc a b) {x : X} (hx : x ∈ odeDomain v a T) (φ : CylindricalTimeFun X (Ioo a T)) :
    ∫ t in Ioo a T, (φ.timeDeriv (odeFlow v a T x t) t +
      ⟪v t (odeFlow v a T x t), φ.spaceGrad (odeFlow v a T x t) t⟫) = 0 := by
  have hab : a ≤ b := hT.1.trans hT.2
  set γ := odeFlow v a T x
  have hγ := h.isODESolOn_odeFlow hT hx
  have hγc : Continuous γ := continuous_odeFlow x
  have hiv : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a T :=
    h.intervalIntegrable_comp hab hγc le_rfl hT.1 hT.2
  set Γ : ℝ → X := fun s ↦ x + ∫ τ in a..s, v τ (γ τ)
  have hΓγ : ∀ s ∈ Icc a T, γ s = Γ s := fun s hs ↦ hγ.2 s hs
  set g : ℝ → ℝ := fun s ↦ φ.timeDeriv (γ s) s + ⟪v s (γ s), φ.spaceGrad (γ s) s⟫
  set H : ℝ → ℝ := fun s ↦ φ (γ s) s
  -- `H′ = g` almost everywhere on `(a, T)`
  have hder : ∀ᵐ s, s ∈ Ioo a T → HasDerivAt H (g s) s := by
    filter_upwards [hiv.ae_hasDerivAt_integral] with s hs hsI
    have hsu : s ∈ uIcc a T := by rw [uIcc_of_le hT.1]; exact Ioo_subset_Icc_self hsI
    have hΓ : HasDerivAt Γ (v s (γ s)) s := (hs hsu a left_mem_uIcc).const_add x
    have hc := φ.hasDerivAt_comp hΓ
    have heq : (fun r ↦ φ (Γ r) r) =ᶠ[𝓝 s] H := by
      filter_upwards [Ioo_mem_nhds hsI.1 hsI.2] with r hr
      simp only [H, hΓγ r (Ioo_subset_Icc_self hr)]
    rw [← hΓγ s (Ioo_subset_Icc_self hsI)] at hc
    exact hc.congr_of_eventuallyEq heq.symm
  -- absolute continuity of `H`, dominated by `Θ(s) = ∫_a^s (‖v(γ)‖ + 1)`
  obtain ⟨L, hL0, hL⟩ := φ.exists_lipschitz
  set Θ : ℝ → ℝ := fun s ↦ ∫ τ in a..s, (‖v τ (γ τ)‖ + 1)
  have hΘint : IntervalIntegrable (fun τ ↦ ‖v τ (γ τ)‖ + 1) volume a T :=
    hiv.norm.add intervalIntegrable_const
  have hΘac : AbsolutelyContinuousOnInterval Θ a T :=
    hΘint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have hdom : ∀ s ∈ uIcc a T, ∀ s' ∈ uIcc a T, dist (H s) (H s') ≤ L * dist (Θ s) (Θ s') := by
    intro s hs s' hs'
    rw [uIcc_of_le hT.1] at hs hs'
    have hsub : ∀ r r', r ∈ Icc a T → r' ∈ Icc a T → r' ≤ r →
        ‖γ r - γ r'‖ + |r - r'| ≤ |Θ r - Θ r'| := by
      intro r r' hr hr' hrr
      have hi1 : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a r :=
        hiv.mono_set (by rw [uIcc_of_le hT.1, uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2)
      have hi2 : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume a r' :=
        hiv.mono_set (by rw [uIcc_of_le hT.1, uIcc_of_le hr'.1]; exact Icc_subset_Icc le_rfl hr'.2)
      have hi3 : IntervalIntegrable (fun τ ↦ ‖v τ (γ τ)‖ + 1) volume r' r :=
        hΘint.mono_set (by
          rw [uIcc_of_le hT.1, uIcc_of_le hrr]; exact Icc_subset_Icc hr'.1 hr.2)
      have hΘd : Θ r - Θ r' = ∫ τ in r'..r, (‖v τ (γ τ)‖ + 1) :=
        intervalIntegral.integral_interval_sub_left
          (hΘint.mono_set (by rw [uIcc_of_le hT.1, uIcc_of_le hr.1]; exact Icc_subset_Icc le_rfl hr.2))
          (hΘint.mono_set (by rw [uIcc_of_le hT.1, uIcc_of_le hr'.1]; exact Icc_subset_Icc le_rfl hr'.2))
      have hγd : γ r - γ r' = ∫ τ in r'..r, v τ (γ τ) := by
        rw [hΓγ r hr, hΓγ r' hr']
        simp only [Γ, add_sub_add_left_eq_sub]
        exact intervalIntegral.integral_interval_sub_left hi1 hi2
      have hiv' : IntervalIntegrable (fun τ ↦ v τ (γ τ)) volume r' r :=
        hiv.mono_set (by rw [uIcc_of_le hT.1, uIcc_of_le hrr]; exact Icc_subset_Icc hr'.1 hr.2)
      rw [hΘd, hγd, abs_of_nonneg (sub_nonneg.2 hrr), abs_of_nonneg
        (intervalIntegral.integral_nonneg hrr fun τ _ ↦ by positivity),
        intervalIntegral.integral_add hiv'.norm intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_one]
      linarith [intervalIntegral.norm_integral_le_integral_norm hrr (f := fun τ ↦ v τ (γ τ))
        (μ := volume)]
    rw [Real.dist_eq, Real.dist_eq]
    refine (hL _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    rcases le_total s' s with hss | hss
    · exact hsub s s' hs hs' hss
    · rw [norm_sub_rev, abs_sub_comm s s', abs_sub_comm (Θ s) (Θ s')]
      exact hsub s' s hs' hs hss
  have hHac : AbsolutelyContinuousOnInterval H a T :=
    AbsolutelyContinuousOnInterval.of_dist_le hΘac hdom
  have hFTC := hHac.integral_deriv_eq_sub
  have hnot : ∀ {r : ℝ}, r = a ∨ r = T → r ∉ φ.timeSupport := by
    rintro r (rfl | rfl) hr
    · exact lt_irrefl _ (φ.timeSupport_subset hr).1
    · exact lt_irrefl _ (φ.timeSupport_subset hr).2
  have hHT : H T = 0 := φ.apply_eq_zero (hnot (Or.inr rfl))
  have hHa : H a = 0 := φ.apply_eq_zero (hnot (Or.inl rfl))
  rw [hHT, hHa, sub_zero] at hFTC
  have hne : ∀ᵐ r ∂(volume : Measure ℝ), r ≠ T :=
    ((Set.countable_singleton T).ae_notMem volume).mono fun r hr ↦ hr
  have hcongr : ∫ r in a..T, deriv H r = ∫ r in a..T, g r := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hder, hne] with r hr hrT hrI
    rw [uIoc_of_le hT.1] at hrI
    exact (hr ⟨hrI.1, lt_of_le_of_ne hrI.2 hrT⟩).deriv
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hT.1]
  exact hcongr.symm.trans hFTC

/-- The laws `μ_t = (X_t)_# μ₀` transported along the characteristics. -/
noncomputable def transportLaw (v : ℝ → X → X) (a T : ℝ) (μ₀ : ProbabilityMeasure X) (t : ℝ) :
    ProbabilityMeasure X :=
  μ₀.map fun x ↦ odeFlow v a T x t

omit [CompleteSpace X] [BorelSpace X] [SecondCountableTopology X] in
theorem transportLaw_toMeasure (μ₀ : ProbabilityMeasure X) (t : ℝ) :
    (transportLaw v a T μ₀ t : Measure X) = (μ₀ : Measure X).map fun x ↦ odeFlow v a T x t :=
  rfl

/-- `t ↦ (X_t)_# μ₀` is narrowly continuous (Lemma 8.1.6). -/
theorem LocCaratheodoryOn.continuous_transportLaw (h : LocCaratheodoryOn v a b) (hT : T ∈ Icc a b)
    (μ₀ : ProbabilityMeasure X) : Continuous (transportLaw v a T μ₀) := by
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  simp only [transportLaw_toMeasure]
  have hF : ∀ s, AEMeasurable (fun x ↦ odeFlow v a T x s) (μ₀ : Measure X) := fun s ↦
    (h.measurable_odeFlow hT s).aemeasurable
  simp_rw [integral_map (hF _) f.continuous.aestronglyMeasurable]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ ‖f‖)
    (.of_forall fun s ↦ (f.continuous.measurable.comp (h.measurable_odeFlow hT s)).aestronglyMeasurable)
    (.of_forall fun s ↦ .of_forall fun x ↦ f.norm_coe_le_norm _) (integrable_const _)
    (.of_forall fun x ↦ ?_)
  exact (f.continuous.comp (continuous_odeFlow x)).tendsto t

/-- **Lemma 8.1.6**: under (8.1.8), if `μ₀`-almost every point has a characteristic on `[a, T]` and
`∫_a^T ∫ |v_t| dμ_t dt < ∞`, then `μ_t = (X_t)_# μ₀` solves the continuity equation in `X × (a, T)`. -/
theorem LocCaratheodoryOn.isContinuityEq_transportLaw (h : LocCaratheodoryOn v a b)
    (hT : T ∈ Icc a b) (μ₀ : ProbabilityMeasure X)
    (hdom : ∀ᵐ x ∂(μ₀ : Measure X), x ∈ odeDomain v a T)
    (hint : ∫⁻ t in Icc a T, ∫⁻ x, ‖v t (odeFlow v a T x t)‖ₑ ∂(μ₀ : Measure X) < ∞) :
    IsContinuityEq (transportLaw v a T μ₀) v (Ioo a T) := by
  have hFu := h.measurable_odeFlow_uncurry hT
  have hvm : ∀ t, Measurable fun y : X ↦ v t y := fun t ↦
    h.measurable.comp (measurable_const.prodMk measurable_id)
  refine
    { measurable_law := ?_
      measurable_vel := h.measurable
      lintegral_lt_top := fun K hK _ ↦ ?_
      weak := fun φ ↦ ?_ }
  · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hrw : ∀ t, (transportLaw v a T μ₀ t : Measure X) s =
        ∫⁻ x, s.indicator 1 (odeFlow v a T x t) ∂(μ₀ : Measure X) := fun t ↦ by
      rw [transportLaw_toMeasure, Measure.map_apply (h.measurable_odeFlow hT t) hs,
        ← lintegral_indicator_one ((h.measurable_odeFlow hT t) hs)]
      rfl
    simp_rw [hrw]
    exact Measurable.lintegral_prod_right'
      (f := fun z : ℝ × X ↦ s.indicator 1 (odeFlow v a T z.2 z.1))
      ((measurable_one.indicator hs).comp hFu)
  · calc ∫⁻ t in K, ∫⁻ y, ‖v t y‖ₑ ∂(transportLaw v a T μ₀ t : Measure X)
        = ∫⁻ t in K, ∫⁻ x, ‖v t (odeFlow v a T x t)‖ₑ ∂(μ₀ : Measure X) := by
          refine lintegral_congr fun t ↦ ?_
          rw [transportLaw_toMeasure, lintegral_map (hvm t).enorm (h.measurable_odeFlow hT t)]
      _ ≤ ∫⁻ t in Icc a T, ∫⁻ x, ‖v t (odeFlow v a T x t)‖ₑ ∂(μ₀ : Measure X) :=
          lintegral_mono_set (hK.trans Ioo_subset_Icc_self)
      _ < ∞ := hint
  · -- Fubini, then the identity along each characteristic
    set G : ℝ → X → ℝ := fun t x ↦ φ.timeDeriv (odeFlow v a T x t) t +
      ⟪v t (odeFlow v a T x t), φ.spaceGrad (odeFlow v a T x t) t⟫
    have hstep : ∀ t, ∫ y, (φ.timeDeriv y t + ⟪v t y, φ.spaceGrad y t⟫)
        ∂(transportLaw v a T μ₀ t : Measure X) = ∫ x, G t x ∂(μ₀ : Measure X) := fun t ↦ by
      rw [transportLaw_toMeasure, integral_map (h.measurable_odeFlow hT t).aemeasurable]
      exact ((φ.continuous_timeDeriv.comp (continuous_id.prodMk continuous_const)).measurable.add
        ((hvm t).inner (φ.continuous_spaceGrad.comp
          (continuous_id.prodMk continuous_const)).measurable)).aestronglyMeasurable
    rw [setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hstep t]
    have hvFm : Measurable fun z : ℝ × X ↦ v z.1 (odeFlow v a T z.2 z.1) :=
      h.measurable.comp (measurable_fst.prodMk hFu)
    have hvF : Integrable (fun z : ℝ × X ↦ v z.1 (odeFlow v a T z.2 z.1))
        ((volume.restrict (Ioo a T)).prod (μ₀ : Measure X)) := by
      refine ⟨hvFm.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral, lintegral_prod _ hvFm.enorm.aemeasurable]
      exact (lintegral_mono_set Ioo_subset_Icc_self).trans_lt hint
    obtain ⟨Cd, hCd⟩ := φ.exists_bound_timeDeriv
    obtain ⟨Cg, hCg⟩ := φ.exists_bound_spaceGrad
    have hpair : Measurable fun z : ℝ × X ↦ (odeFlow v a T z.2 z.1, z.1) := hFu.prodMk measurable_fst
    have h1 := φ.continuous_timeDeriv.measurable.comp hpair
    have h2 := φ.continuous_spaceGrad.measurable.comp hpair
    have hGm : Measurable (Function.uncurry G) := h1.add (hvFm.inner h2)
    have hbd : Integrable (fun z : ℝ × X ↦ Cd + Cg * ‖v z.1 (odeFlow v a T z.2 z.1)‖)
        ((volume.restrict (Ioo a T)).prod (μ₀ : Measure X)) :=
      (integrable_const Cd).add (hvF.norm.const_mul Cg)
    have hG : Integrable (Function.uncurry G) ((volume.restrict (Ioo a T)).prod (μ₀ : Measure X)) := by
      refine hbd.mono' hGm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
      simp only [Function.uncurry, G, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add (hCd _ _) ?_)
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hCg _ _) (norm_nonneg _)
    rw [integral_integral_swap hG]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [hdom] with x hx
    exact h.integral_along_odeFlow_eq_zero hT hx φ

end Transport

end GradientFlows
