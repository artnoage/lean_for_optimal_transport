module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch8.FlowDifferentiability

/-!
# Tools for AGS Proposition 8.1.7 (uniqueness and comparison for the continuity equation)

* `ballRetraction ρ`: the radial retraction onto `closedBall 0 ρ`, `1`-Lipschitz in an inner product space
  (`norm_ballRetraction_sub_le`); it extends a field from a ball with the same bounds, as in (8.1.17).
* `exists_smooth_cutoff`, `hasFDerivAt_cutoff_scale`: the cutoffs `χ_R` of (8.1.16), with `|∇χ_R| ≤ C / R`.
* `le_of_forall_integral_contDiff_le`: finite measures on a finite-dimensional space compare as their
  integrals of smooth compactly supported functions with values in `[0, 1]`;
  `nonpos_of_forall_integral_bump_nonpos`: the same in time, for a function continuous on `[0, T]`.
* `C1Field.norm_flow_fst_sub_le`, `C1Field.norm_dualDeriv_inl_le`: for the space–time field
  `(x, τ) ↦ (w_τ(x), 1)`, the flow is Lipschitz in space with constant `exp(∫ ℓ)` when `ℓ` bounds the spatial
  Lipschitz constants of `w`; hence the dual function of Remark 8.1.5 has spatial gradient at most
  `H · sup|Dψ| · exp(∫ ℓ)`, the uniform bound used in the proof of Proposition 8.1.7.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal RealInnerProductSpace

namespace GradientFlows

section BallRetraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial retraction of `E` onto `closedBall 0 ρ`. -/
noncomputable def ballRetraction (ρ : ℝ) (x : E) : E := if ‖x‖ ≤ ρ then x else (ρ / ‖x‖) • x

theorem ballRetraction_of_mem {ρ : ℝ} {x : E} (hx : ‖x‖ ≤ ρ) : ballRetraction ρ x = x := ite_eq_left hx

theorem norm_ballRetraction_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) : ‖ballRetraction ρ x‖ ≤ ρ := by
  unfold ballRetraction
  split_ifs with hx
  · exact hx
  · have hx0 : 0 < ‖x‖ := hρ.trans_lt (not_le.1 hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hρ hx0.le), div_mul_cancel₀ _ hx0.ne']

/-- The variational inequality of the projection onto the ball. -/
theorem inner_sub_ballRetraction_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x : E) {k : E} (hk : ‖k‖ ≤ ρ) :
    ⟪x - ballRetraction ρ x, k - ballRetraction ρ x⟫ ≤ 0 := by
  unfold ballRetraction
  split_ifs with hx
  · simp
  · have hx0 : 0 < ‖x‖ := hρ.trans_lt (not_le.1 hx)
    have hlam : 0 ≤ 1 - ρ / ‖x‖ := by rw [sub_nonneg, div_le_one hx0]; exact (not_le.1 hx).le
    rw [show x - (ρ / ‖x‖) • x = (1 - ρ / ‖x‖) • x by rw [sub_smul, one_smul], inner_smul_left,
      inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]
    refine mul_nonpos_of_nonneg_of_nonpos hlam ?_
    have h1 : ⟪x, k⟫ ≤ ‖x‖ * ρ :=
      (real_inner_le_norm x k).trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _))
    have h2 : ρ / ‖x‖ * ‖x‖ ^ 2 = ‖x‖ * ρ := by field_simp
    linarith

/-- The radial retraction onto a ball is `1`-Lipschitz. -/
theorem norm_ballRetraction_sub_le {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : E) :
    ‖ballRetraction ρ x - ballRetraction ρ y‖ ≤ ‖x - y‖ := by
  set p := ballRetraction ρ x
  set q := ballRetraction ρ y
  have h1 := inner_sub_ballRetraction_le hρ x (norm_ballRetraction_le hρ y)
  have h2 := inner_sub_ballRetraction_le hρ y (norm_ballRetraction_le hρ x)
  have key : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    have e1 : ⟪x - p, q - p⟫ = -⟪x - p, p - q⟫ := by rw [← inner_neg_right, neg_sub]
    have e2 : ⟪x - y, p - q⟫ = ⟪x - p, p - q⟫ + ⟪p - q, p - q⟫ - ⟪y - q, p - q⟫ := by
      rw [show x - y = (x - p) + (p - q) - (y - q) by abel, inner_sub_left, inner_add_left]
    simp only [p, q] at *
    linarith
  rcases (norm_nonneg (p - q)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · have := key.trans (real_inner_le_norm _ _)
    rw [sq] at this
    exact le_of_mul_le_mul_right this h

end BallRetraction

section Cutoff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth radial-type cutoff: `1` on the unit ball, `0` outside the ball of radius `2`. -/
theorem exists_smooth_cutoff : ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
    (∀ x, ‖x‖ ≤ 1 → χ x = 1) ∧ (∀ x, 2 ≤ ‖x‖ → χ x = 0) ∧ ∃ C, 0 ≤ C ∧ ∀ x, ‖fderiv ℝ χ x‖ ≤ C := by
  obtain ⟨χ, hχ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
    (isOpen_ball (x := (0 : E)) (ε := 2)) isClosed_closedBall (closedBall_subset_ball one_lt_two)
  have hcs : HasCompactSupport χ := HasCompactSupport.intro' (isCompact_closedBall (0 : E) 2)
    isClosed_closedBall fun x hx ↦ by
      rw [← Function.notMem_support, hsupp]; exact fun h ↦ hx (ball_subset_closedBall h)
  obtain ⟨C, hC⟩ := (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  refine ⟨χ, hχ, fun x ↦ hrange ⟨x, rfl⟩, fun x hx ↦ (hone x).1 (by simpa using hx), fun x hx ↦ ?_,
    C, (norm_nonneg _).trans (hC 0), hC⟩
  rw [← Function.notMem_support, hsupp]; simpa using hx

omit [FiniteDimensional ℝ E] in
/-- The rescaled cutoff `χ_R(x) = χ(x / R)` and its gradient bound `C / R`. -/
theorem hasFDerivAt_cutoff_scale {χ : E → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) {C R : ℝ} (hR : 0 < R)
    (hC : ∀ x, ‖fderiv ℝ χ x‖ ≤ C) (x : E) :
    HasFDerivAt (fun y ↦ χ (R⁻¹ • y)) ((fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)) x ∧
      ‖(fderiv ℝ χ (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ E)‖ ≤ C / R := by
  constructor
  · have h1 : HasFDerivAt (fun y : E ↦ R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    exact ((hχ.differentiable (by simp)) _).hasFDerivAt.comp x h1
  · refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ χ (R⁻¹ • x)‖ * ‖R⁻¹ • ContinuousLinearMap.id ℝ E‖ ≤ C * R⁻¹ := by
          refine mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le)]
          exact mul_le_of_le_one_right (inv_nonneg.2 hR.le) ContinuousLinearMap.norm_id_le
      _ = C / R := by rw [div_eq_mul_inv]

end Cutoff

section Compare

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Two finite measures on a finite-dimensional space compare as their integrals of smooth,
compactly supported functions with values in `[0, 1]` do. -/
theorem le_of_forall_integral_contDiff_le {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → range f ⊆ Icc 0 1 →
      ∫ x, f x ∂μ ≤ ∫ x, f x ∂ν) : μ ≤ ν := by
  have hopen : ∀ U : Set E, IsOpen U → μ U ≤ ν U := by
    intro U hU
    rw [hU.measure_eq_iSup_isCompact μ]
    refine iSup₂_le fun K hKU ↦ iSup_le fun hK ↦ ?_
    obtain ⟨r, hr⟩ := hK.isBounded.subset_ball 0
    obtain ⟨f, hf, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (hU.inter isOpen_ball) hK.isClosed (subset_inter hKU hr)
    have hcs : HasCompactSupport f := by
      refine HasCompactSupport.intro' (isCompact_closedBall (0 : E) r) isClosed_closedBall
        fun x hx ↦ ?_
      rw [← Function.notMem_support, hsupp]
      exact fun h' ↦ hx (ball_subset_closedBall h'.2)
    have h0 : ∀ x, 0 ≤ f x := fun x ↦ (hrange ⟨x, rfl⟩).1
    have h1 : ∀ x, f x ≤ 1 := fun x ↦ (hrange ⟨x, rfl⟩).2
    have hfi : ∀ ρ : Measure E, [IsFiniteMeasure ρ] → Integrable f ρ := fun ρ _ ↦
      Integrable.of_bound hf.continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)
    have hK1 : μ.real K ≤ ∫ x, f x ∂μ := by
      rw [← integral_indicator_one hK.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hK.measurableSet) (hfi μ) fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [indicator_of_mem hx, Pi.one_apply, (hone x).1 hx]
      · rw [indicator_of_notMem hx]; exact h0 x
    have hU1 : ∫ x, f x ∂ν ≤ ν.real U := by
      rw [← integral_indicator_one hU.measurableSet]
      refine integral_mono (hfi ν) ((integrable_const 1).indicator hU.measurableSet) fun x ↦ ?_
      by_cases hx : x ∈ U
      · rw [indicator_of_mem hx, Pi.one_apply]; exact h1 x
      · rw [indicator_of_notMem hx]
        have : x ∉ Function.support f := by rw [hsupp]; exact fun h' ↦ hx h'.1
        rw [Function.notMem_support] at this; rw [this]
    have := (hK1.trans (h f hf hcs hrange)).trans hU1
    rw [measureReal_def, measureReal_def] at this
    exact (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 this
  refine Measure.le_iff.2 fun A _ ↦ ?_
  rw [Set.measure_eq_iInf_isOpen A ν]
  exact le_iInf₂ fun U hAU ↦ le_iInf fun hU ↦ (measure_mono hAU).trans (hopen U hU)

end Compare

/-- A function continuous on `[0, T]` whose integrals against all smooth bumps in `(0, T)` are
nonpositive is nonpositive on `(0, T]`. -/
theorem nonpos_of_forall_integral_bump_nonpos {g : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hg : ContinuousOn g (Icc 0 T))
    (h : ∀ θ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) θ → HasCompactSupport θ → tsupport θ ⊆ Ioo 0 T →
      range θ ⊆ Icc 0 1 → ∫ t in Ioo 0 T, θ t * g t ≤ 0) :
    ∀ t ∈ Ioc 0 T, g t ≤ 0 := by
  have hin : ∀ t ∈ Ioo 0 T, g t ≤ 0 := by
    intro t₀ ht₀
    by_contra hpos
    push Not at hpos
    have hca : ContinuousAt g t₀ := hg.continuousAt (Icc_mem_nhds ht₀.1 ht₀.2)
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hca (g t₀ / 2) (half_pos hpos)
    set δ' := min δ (min t₀ (T - t₀)) / 2
    have hδ' : 0 < δ' := by have := ht₀.1; have := ht₀.2; positivity
    have hδ'δ : δ' < δ := by simp only [δ']; linarith [min_le_left δ (min t₀ (T - t₀))]
    have hδ't : δ' < t₀ := by
      simp only [δ']; linarith [min_le_right δ (min t₀ (T - t₀)), min_le_left t₀ (T - t₀), ht₀.1]
    have hδ'T : δ' < T - t₀ := by
      simp only [δ']
      linarith [min_le_right δ (min t₀ (T - t₀)), min_le_right t₀ (T - t₀), sub_pos.2 ht₀.2]
    obtain ⟨θ, hθ, hrange, hsupp, hone⟩ := exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      (isOpen_Ioo (a := t₀ - δ') (b := t₀ + δ')) isClosed_singleton
      (singleton_subset_iff.2 ⟨by linarith, by linarith⟩)
    have hθ0 : ∀ t, 0 ≤ θ t := fun t ↦ (hrange ⟨t, rfl⟩).1
    have htsupp : tsupport θ ⊆ Icc (t₀ - δ') (t₀ + δ') := by
      rw [tsupport, hsupp]; exact closure_minimal Ioo_subset_Icc_self isClosed_Icc
    have hcs : HasCompactSupport θ := HasCompactSupport.intro' isCompact_Icc isClosed_Icc
      fun t ht ↦ image_eq_zero_of_notMem_tsupport fun h' ↦ ht (htsupp h')
    have hsub : tsupport θ ⊆ Ioo 0 T := htsupp.trans (Icc_subset_Ioo (by linarith) (by linarith))
    have hgpos : ∀ t ∈ Ioo (t₀ - δ') (t₀ + δ'), g t₀ / 2 < g t := by
      intro t ht
      have : dist t t₀ < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2]
      have h2 := hδg this
      rw [Real.dist_eq, abs_lt] at h2
      linarith [h2.1]
    have hcont : ContinuousOn (fun t ↦ θ t * g t) (Icc 0 T) := hθ.continuous.continuousOn.mul hg
    have hnn : ∀ t ∈ Ioo 0 T, 0 ≤ θ t * g t := by
      intro t ht
      by_cases hts : t ∈ Ioo (t₀ - δ') (t₀ + δ')
      · exact mul_nonneg (hθ0 t) ((half_pos hpos).le.trans (hgpos t hts).le)
      · have : θ t = 0 := by rw [← Function.notMem_support, hsupp]; exact hts
        rw [this, zero_mul]
    have hint : IntegrableOn (fun t ↦ θ t * g t) (Ioo 0 T) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hpos' : 0 < ∫ t in Ioo 0 T, θ t * g t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo hnn) hint]
      have hss : Ioo (t₀ - δ') (t₀ + δ') ⊆ Function.support (fun t ↦ θ t * g t) ∩ Ioo 0 T := by
        intro t ht
        have hθt : θ t ≠ 0 := by
          have : t ∈ Function.support θ := by rw [hsupp]; exact ht
          exact this
        exact ⟨mul_ne_zero hθt ((half_pos hpos).trans (hgpos t ht)).ne',
          by linarith [ht.1], by linarith [ht.2]⟩
      refine lt_of_lt_of_le ?_ (measure_mono hss)
      rw [Real.volume_Ioo]
      simp only [ENNReal.ofReal_pos]
      linarith
    exact absurd (h θ hθ hcs hsub hrange) (not_le.2 hpos')
  intro t ht
  rcases ht.2.lt_or_eq with htT | rfl
  · exact hin t ⟨ht.1, htT⟩
  · have hcw : ContinuousWithinAt g (Ioo 0 t) t :=
      (hg t ⟨ht.1.le, le_rfl⟩).mono Ioo_subset_Icc_self
    have : (𝓝[Ioo 0 t] t).NeBot := by rw [nhdsWithin_Ioo_eq_nhdsLT ht.1]; infer_instance
    exact le_of_tendsto hcw (eventually_nhdsWithin_of_forall fun s hs ↦ hin s hs)


section SpatialLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {w : ℝ → E → E} {DW : E × ℝ → (E × ℝ) →L[ℝ] (E × ℝ)} {L : ℝ}
  {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → (E × ℝ) →L[ℝ] ℝ} {C : ℝ} {ℓ : ℝ → ℝ}

theorem C1Field.flow_fst_eq (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L) {H : ℝ}
    (hH : 0 ≤ H) (z : E × ℝ) {s : ℝ} (hs : s ∈ Icc 0 H) :
    (h.flow hH z s).1 = z.1 + ∫ τ in (0 : ℝ)..s, w (h.flow hH z τ).2 (h.flow hH z τ).1 := by
  have hc : Continuous fun τ ↦ (w (h.flow hH z τ).2 (h.flow hH z τ).1, (1 : ℝ)) :=
    h.differentiable.continuous.comp (h.continuous_flow hH z)
  rw [h.flow_eq hH z s hs, Prod.fst_add]
  congr 1
  have := (ContinuousLinearMap.fst ℝ E ℝ).intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 s)
  simp only [ContinuousLinearMap.coe_fst'] at this
  exact this.symm

/-- Spatial Lipschitz estimate of the space–time flow with a time-dependent Lipschitz constant `ℓ`
of `w`: `‖X(x) − X(x′)‖ ≤ ‖x − x′‖ exp(∫ ℓ)`. -/
theorem C1Field.norm_flow_fst_sub_le (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L)
    {H : ℝ} (hH : 0 ≤ H) (hℓ : Integrable ℓ) (hℓ0 : ∀ t, 0 ≤ ℓ t)
    (hlip : ∀ t x y, ‖w t x - w t y‖ ≤ ℓ t * ‖x - y‖) (x x' : E) (t : ℝ) {s : ℝ} (hs : s ∈ Icc 0 H) :
    ‖(h.flow hH (x, t) s).1 - (h.flow hH (x', t) s).1‖ ≤ ‖x - x'‖ * Real.exp (∫ r, ℓ r) := by
  set Φ := h.flow hH (x, t)
  set Ψ := h.flow hH (x', t)
  set u : ℝ → ℝ := fun τ ↦ ‖(Φ τ).1 - (Ψ τ).1‖
  have hΦc : Continuous Φ := h.continuous_flow hH _
  have hΨc : Continuous Ψ := h.continuous_flow hH _
  have huc : Continuous u := ((continuous_fst.comp hΦc).sub (continuous_fst.comp hΨc)).norm
  have hwc : Continuous fun z : E × ℝ ↦ w z.2 z.1 := continuous_fst.comp h.differentiable.continuous
  set k : ℝ → ℝ := fun τ ↦ ℓ (t + τ)
  have hk : Integrable k := hℓ.comp_add_left t
  have hsnd : ∀ τ ∈ Icc (0 : ℝ) H, (Φ τ).2 = (Ψ τ).2 := fun τ hτ ↦ by
    simp only [Φ, Ψ, h.flow_snd hH _ hτ]
  have hrec : ∀ s ∈ Icc (0 : ℝ) H, u s ≤ ‖x - x'‖ + ∫ τ in (0 : ℝ)..s, k τ * u τ := by
    intro s hs
    have hA : Continuous fun τ ↦ w (Φ τ).2 (Φ τ).1 := hwc.comp hΦc
    have hB : Continuous fun τ ↦ w (Ψ τ).2 (Ψ τ).1 := hwc.comp hΨc
    simp only [u]
    rw [h.flow_fst_eq hH _ hs, h.flow_fst_eq hH _ hs]
    calc ‖(x, t).1 + (∫ τ in (0 : ℝ)..s, w (Φ τ).2 (Φ τ).1) -
          ((x', t).1 + ∫ τ in (0 : ℝ)..s, w (Ψ τ).2 (Ψ τ).1)‖
        = ‖(x - x') + ∫ τ in (0 : ℝ)..s, (w (Φ τ).2 (Φ τ).1 - w (Ψ τ).2 (Ψ τ).1)‖ := by
          rw [intervalIntegral.integral_sub (hA.intervalIntegrable _ _) (hB.intervalIntegrable _ _)]
          congr 1; abel
      _ ≤ ‖x - x'‖ + ∫ τ in (0 : ℝ)..s, k τ * u τ := by
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
          refine intervalIntegral.integral_mono_on hs.1 ((hA.sub hB).norm.intervalIntegrable _ _)
            ((hk.intervalIntegrable).mul_continuousOn huc.continuousOn) fun τ hτ ↦ ?_
          have hτ' : τ ∈ Icc (0 : ℝ) H := ⟨hτ.1, hτ.2.trans hs.2⟩
          rw [hsnd τ hτ', show (Ψ τ).2 = t + τ by simp only [Ψ, h.flow_snd hH _ hτ']]
          exact hlip _ _ _
  have hG := le_mul_exp_integral_of_le_add_integral (u := u) (ℓ := k) (a := 0) (b := H)
    hk.intervalIntegrable (Eventually.of_forall fun τ _ ↦ hℓ0 _) huc.continuousOn hrec s hs
  refine hG.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _))
  rw [intervalIntegral.integral_of_le hs.1]
  calc ∫ τ in Ioc 0 s, k τ ≤ ∫ τ, k τ :=
        setIntegral_le_integral hk (Eventually.of_forall fun τ ↦ hℓ0 _)
    _ = ∫ r, ℓ r := integral_add_left_eq_self ℓ t

/-- **Uniform gradient bound for the dual function**: the spatial derivative of
`ϕ(x, t) = −∫_0^H ψ(Φ_h(x, t)) dh` is at most `H · C · exp(∫ ℓ)`, independently of the smoothness of `w`
beyond its spatial Lipschitz constants `ℓ`. -/
theorem C1Field.norm_dualDeriv_inl_le (h : C1Field (fun z : E × ℝ ↦ (w z.2 z.1, (1 : ℝ))) DW L)
    {H : ℝ} (hH : 0 ≤ H) (hψ : ∀ z, HasFDerivAt ψ (Dψ z) z) (hDψ : Continuous Dψ)
    (hDψb : ∀ z, ‖Dψ z‖ ≤ C) (hℓ : Integrable ℓ) (hℓ0 : ∀ t, 0 ≤ ℓ t)
    (hlip : ∀ t x y, ‖w t x - w t y‖ ≤ ℓ t * ‖x - y‖) (x : E) (t : ℝ) (u : E) :
    ‖h.dualDeriv hH Dψ (x, t) (u, 0)‖ ≤ H * C * Real.exp (∫ r, ℓ r) * ‖u‖ := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hDψb 0)
  set K := H * C * Real.exp (∫ r, ℓ r)
  have hK : 0 ≤ K := by positivity
  have hψlip : ∀ p q, |ψ p - ψ q| ≤ C * ‖p - q‖ := by
    have hl : LipschitzWith C.toNNReal ψ := lipschitzWith_of_nnnorm_fderiv_le
      (fun z ↦ (hψ z).differentiableAt) fun z ↦ by
        rw [← NNReal.coe_le_coe, coe_nnnorm, (hψ z).fderiv, Real.coe_toNNReal _ hC]; exact hDψb z
    intro p q
    have := hl.dist_le_mul p q
    rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC] at this
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun z ↦ (hψ z).continuousAt
  set g : E → ℝ := fun y ↦ h.dualFun hH ψ (y, t)
  have hg : LipschitzWith K.toNNReal g := by
    refine LipschitzWith.of_dist_le_mul fun y y' ↦ ?_
    rw [Real.coe_toNNReal _ hK, Real.dist_eq, dist_eq_norm]
    simp only [g, C1Field.dualFun]
    have hi : ∀ z, IntervalIntegrable (fun τ ↦ ψ (h.flow hH z τ)) volume 0 H := fun z ↦
      (hψc.comp (h.continuous_flow hH z)).intervalIntegrable _ _
    rw [neg_sub_neg, ← intervalIntegral.integral_sub (hi _) (hi _)]
    refine (intervalIntegral.abs_integral_le_integral_abs hH).trans ?_
    calc ∫ τ in (0 : ℝ)..H, |ψ (h.flow hH (y', t) τ) - ψ (h.flow hH (y, t) τ)|
        ≤ ∫ τ in (0 : ℝ)..H, C * (‖y - y'‖ * Real.exp (∫ r, ℓ r)) := by
          refine intervalIntegral.integral_mono_on hH
            (((hψc.comp (h.continuous_flow hH _)).sub
              (hψc.comp (h.continuous_flow hH _))).abs.intervalIntegrable _ _)
            intervalIntegrable_const fun τ hτ ↦ (hψlip _ _).trans (mul_le_mul_of_nonneg_left ?_ hC)
          have h1 := h.norm_flow_fst_sub_le hH hℓ hℓ0 hlip y' y t hτ
          have h2 : (h.flow hH (y', t) τ).2 = (h.flow hH (y, t) τ).2 := by
            rw [h.flow_snd hH _ hτ, h.flow_snd hH _ hτ]
          rw [Prod.norm_def, Prod.snd_sub, h2, sub_self, norm_zero, norm_sub_rev y y']
          exact (max_le le_rfl (by positivity)).trans h1
      _ = K * ‖y - y'‖ := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; simp only [K]; ring
  have hgd := (h.hasFDerivAt_dualFun hH hψ hDψ hDψb (x, t)).comp x
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x t)
  have := hgd.le_of_lipschitz hg
  rw [Real.coe_toNNReal _ hK] at this
  calc ‖h.dualDeriv hH Dψ (x, t) (u, 0)‖
      = ‖((h.dualDeriv hH Dψ (x, t)).comp (ContinuousLinearMap.inl ℝ E ℝ)) u‖ := rfl
    _ ≤ K * ‖u‖ := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right this (norm_nonneg _))

end SpatialLipschitz

end GradientFlows
