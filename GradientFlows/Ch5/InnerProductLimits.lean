module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). Written by claude. -/

public import GradientFlows.Ch5.WeakHilbertConvergence

/-!
# AGS Lemma 5.2.4: convergence of `∫ ⟪x₁, x₂⟫`

Formalises `AGS-5.2.4` (pp. 120–121). Let `E` be a separable Hilbert space and `E_ϖ` the same space
with the weak norm (5.1.27) (`WeakNormSpace d`). If `μₙ → μ` narrowly in `P(E × E_ϖ)`, the moments
`∫ |x₁|ᵖ + |x₂|^q dμₙ` are bounded (5.2.15) with `p⁻¹ + q⁻¹ = 1`, and one of the marginal families
has uniformly integrable moments, then `∫ ⟪x₁, x₂⟫ dμₙ → ∫ ⟪x₁, x₂⟫ dμ`.

The uniform integrability of the marginal moments is phrased on the product, as uniform
integrability of `z ↦ |z₁|ᵖ` (or `z ↦ |z₂|^q`) with respect to `{μₙ}`; by the change of variables
formula this is the same as uniform integrability of the moments of `π¹_# μₙ` (or `π²_# μₙ`).

The proof follows the book: `|x₁| |x₂|` is uniformly integrable, and Proposition 5.1.10 applies
with the closed sets `E × B_R`, on which `⟪x₁, x₂⟫` is continuous. Uniform integrability of the
product is obtained from a weighted Young inequality, `ab ≤ δ aᵖ + c_δ b^q`, through the general
criterion `UnifIntegrableWRT.of_forall_le_mul_add`.

## Main theorems
* `GradientFlows.UnifIntegrableWRT.of_forall_le_mul_add` — `h ≤ δ F + G_δ` for every `δ > 0`, with
  `∫ F` bounded and `G_δ` uniformly integrable, implies `h` uniformly integrable.
* `GradientFlows.unifIntegrableWRT_mul` — `a b` is uniformly integrable when `aᵖ` has bounded
  integrals and `b^q` is uniformly integrable.
* `GradientFlows.WeakNormData.continuousOn_inner` — `⟪x₁, x₂⟫` is continuous on `E × B_R` for the
  topology of `E × E_ϖ`.
* `GradientFlows.WeakNormData.tendsto_integral_inner` — Lemma 5.2.4.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace GradientFlows

variable {X : Type*} [MeasurableSpace X]

/-- A function dominated, for every `δ > 0`, by `δ F + G_δ` with `F` of bounded integrals and
`G_δ` uniformly integrable is uniformly integrable. -/
theorem UnifIntegrableWRT.of_forall_le_mul_add {h F : X → ℝ≥0∞} {K : Set (Measure X)}
    (hFm : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hFC : ∀ μ ∈ K, ∫⁻ x, F x ∂μ ≤ C)
    (hdom : ∀ δ : ℝ≥0, 0 < δ → ∃ G : X → ℝ≥0∞, Measurable G ∧ UnifIntegrableWRT G K ∧
      ∀ x, h x ≤ δ * F x + G x) :
    UnifIntegrableWRT h K := by
  intro ε hε
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := 2 * C) (b := ε / 2)
    (ENNReal.mul_ne_top (by norm_num) hC) (ENNReal.half_pos hε.ne').ne'
  obtain ⟨G, hGm, hGUI, hle⟩ := hdom δ hδ
  obtain ⟨k₀, hk₀⟩ := hGUI (ε / 2) (ENNReal.half_pos hε.ne')
  refine ⟨2 * k₀, fun μ hμ ↦ ?_⟩
  set T := {x | (k₀ : ℝ≥0∞) ≤ G x}
  have hT : MeasurableSet T := measurableSet_le measurable_const hGm
  have hpt : ∀ x ∈ {x | ((2 * k₀ : ℝ≥0) : ℝ≥0∞) ≤ h x},
      h x ≤ 2 * δ * F x + T.indicator G x := by
    intro x hx
    simp only [mem_ofPred_eq, ENNReal.coe_mul, ENNReal.coe_ofNat] at hx
    by_cases hxT : x ∈ T
    · rw [indicator_of_mem hxT]
      calc h x ≤ δ * F x + G x := hle x
        _ ≤ 2 * δ * F x + G x := by
          gcongr
          exact le_mul_of_one_le_left (zero_le) one_le_two
    · rw [indicator_of_notMem hxT, add_zero]
      have hG : G x < k₀ := lt_of_not_ge hxT
      have hkF : (k₀ : ℝ≥0∞) ≤ δ * F x := by
        by_contra hlt
        rw [not_le] at hlt
        have : h x < 2 * k₀ := lt_of_le_of_lt (hle x) (by
          rw [two_mul]; exact ENNReal.add_lt_add hlt hG)
        exact absurd hx (not_le.2 this)
      calc h x ≤ δ * F x + G x := hle x
        _ ≤ δ * F x + δ * F x := add_le_add le_rfl (hG.le.trans hkF)
        _ = 2 * δ * F x := by rw [← two_mul, mul_assoc]
  calc ∫⁻ x in {x | ((2 * k₀ : ℝ≥0) : ℝ≥0∞) ≤ h x}, h x ∂μ
      ≤ ∫⁻ x in {x | ((2 * k₀ : ℝ≥0) : ℝ≥0∞) ≤ h x}, (2 * δ * F x + T.indicator G x) ∂μ :=
        setLIntegral_mono ((hFm.const_mul _).add (hGm.indicator hT)) hpt
    _ ≤ ∫⁻ x, (2 * δ * F x + T.indicator G x) ∂μ := setLIntegral_le_lintegral _ _
    _ = 2 * δ * ∫⁻ x, F x ∂μ + ∫⁻ x in T, G x ∂μ := by
        rw [lintegral_add_left (hFm.const_mul _), lintegral_const_mul _ hFm,
          lintegral_indicator hT]
    _ ≤ 2 * δ * C + ε / 2 := add_le_add (by gcongr; exact hFC μ hμ) (hk₀ μ hμ)
    _ ≤ ε / 2 + ε / 2 := by
        gcongr
        rw [mul_assoc, mul_comm (δ : ℝ≥0∞), ← mul_assoc, mul_comm]
        exact hδC.le
    _ = ε := ENNReal.add_halves ε

/-- Young's inequality with a weight: `a b ≤ δ aᵖ + c_δ b^q`. -/
theorem mul_le_mul_rpow_add_mul_rpow (a b : ℝ≥0∞) {p q : ℝ} (hpq : p.HolderConjugate q)
    {δ : ℝ≥0} (hδ : 0 < δ) :
    a * b ≤ δ * a ^ p + ((δ : ℝ≥0∞) ^ (1 / p))⁻¹ ^ q * b ^ q := by
  set t : ℝ≥0∞ := (δ : ℝ≥0∞) ^ (1 / p) with ht
  have hp0 : 0 < p := hpq.pos
  have ht0 : t ≠ 0 := by
    rw [ht]; exact (ENNReal.rpow_pos (by exact_mod_cast hδ) ENNReal.coe_ne_top).ne'
  have httop : t ≠ ∞ := by
    rw [ht]; exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.coe_ne_top
  have htp : t ^ p = δ := by
    rw [ht, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  have hab : a * b = (t * a) * (t⁻¹ * b) := by
    rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel ht0 httop, one_mul]
  have hdiv : ∀ (x : ℝ≥0∞) {r : ℝ}, 1 ≤ r → x / ENNReal.ofReal r ≤ x := fun x r hr ↦
    ENNReal.div_le_of_le_mul (le_mul_of_one_le_right (zero_le) (by simpa using hr))
  calc a * b = (t * a) * (t⁻¹ * b) := hab
    _ ≤ (t * a) ^ p / ENNReal.ofReal p + (t⁻¹ * b) ^ q / ENNReal.ofReal q :=
        ENNReal.young_inequality _ _ hpq
    _ ≤ (t * a) ^ p + (t⁻¹ * b) ^ q := add_le_add (hdiv _ hpq.lt.le)
        (hdiv _ hpq.symm.lt.le)
    _ = δ * a ^ p + t⁻¹ ^ q * b ^ q := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, htp,
          ENNReal.mul_rpow_of_nonneg _ _ hpq.symm.pos.le]

/-- Young's inequality with a weight, constant in `ℝ≥0`. -/
theorem exists_mul_le_mul_rpow_add_mul_rpow {p q : ℝ} (hpq : p.HolderConjugate q) {δ : ℝ≥0}
    (hδ : 0 < δ) : ∃ c : ℝ≥0, ∀ a b : ℝ≥0∞, a * b ≤ δ * a ^ p + c * b ^ q := by
  have ht0 : (δ : ℝ≥0∞) ^ (1 / p) ≠ 0 :=
    (ENNReal.rpow_pos (by exact_mod_cast hδ) ENNReal.coe_ne_top).ne'
  have hc : ((δ : ℝ≥0∞) ^ (1 / p))⁻¹ ^ q ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg hpq.symm.pos.le (ENNReal.inv_ne_top.2 ht0)
  exact ⟨_, fun a b ↦ (mul_le_mul_rpow_add_mul_rpow a b hpq hδ).trans_eq
    (by rw [ENNReal.coe_toNNReal hc])⟩

/-- `a b` is uniformly integrable when `aᵖ` has bounded integrals and `b^q` is uniformly integrable. -/
theorem unifIntegrableWRT_mul {a b : X → ℝ≥0∞} {K : Set (Measure X)} (ha : Measurable a)
    (hb : Measurable b) {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (haC : ∀ μ ∈ K, ∫⁻ x, a x ^ p ∂μ ≤ C) (hbUI : UnifIntegrableWRT (fun x ↦ b x ^ q) K) :
    UnifIntegrableWRT (fun x ↦ a x * b x) K := by
  refine UnifIntegrableWRT.of_forall_le_mul_add (ha.pow_const p) hC haC fun δ hδ ↦ ?_
  obtain ⟨c, hc⟩ := exists_mul_le_mul_rpow_add_mul_rpow hpq hδ
  refine ⟨fun x ↦ c * b x ^ q, (hb.pow_const q).const_mul _, ?_, fun x ↦ hc _ _⟩
  exact (hbUI.const_add_mul (hb.pow_const q) 0 c).mono_fun fun x ↦ by simp

section Inner

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  (d : WeakNormData ι E)

/-- The strong closed ball, seen in `E_ϖ`. -/
theorem WeakNormData.setOf_norm_val_le_eq (R : ℝ) :
    {w : WeakNormSpace d | ‖w.val‖ ≤ R} = d.toWeakNormCLM '' Metric.closedBall 0 R := by
  ext w
  obtain ⟨x, rfl⟩ := d.toWeakNormCLM_surjective w
  simp [WeakNormData.toWeakNormCLM_val, d.toWeakNormCLM_injective.eq_iff]

/-- `⟪x₁, x₂⟫` is continuous on `E × B_R` for the topology of `E × E_ϖ`. -/
theorem WeakNormData.continuousOn_inner (R : ℝ) :
    ContinuousOn (fun z : E × WeakNormSpace d ↦ ⟪z.1, z.2.val⟫)
      {z | ‖z.2.val‖ ≤ R} := by
  intro z hz
  have hB : ContinuousOn (fun w : WeakNormSpace d ↦ toWeakSpace ℝ E w.val)
      {w : WeakNormSpace d | ‖w.val‖ ≤ R} := by
    rw [d.setOf_norm_val_le_eq]
    exact d.continuousOn_weakNorm_to_weakSpace_of_isBounded Metric.isBounded_closedBall
  -- `w ↦ ⟪z.1, w.val⟫` is continuous on the ball
  have h2 : ContinuousWithinAt (fun y : E × WeakNormSpace d ↦ ⟪z.1, y.2.val⟫)
      {y | ‖y.2.val‖ ≤ R} z := by
    have hl : Continuous fun v : WeakSpace ℝ E ↦ ⟪z.1, (toWeakSpace ℝ E).symm v⟫ :=
      (WeakBilin.eval_continuous _ ((innerSL ℝ z.1) : E →L[ℝ] ℝ))
    exact (hl.continuousAt.comp_continuousWithinAt
      ((hB.comp continuous_snd.continuousOn fun y hy ↦ hy) z hz)).congr (fun y _ ↦ by simp)
      (by simp)
  -- the remainder `⟪y.1 - z.1, y.2.val⟫` tends to zero
  have h1 : Tendsto (fun y : E × WeakNormSpace d ↦ ⟪y.1 - z.1, y.2.val⟫)
      (𝓝[{y | ‖y.2.val‖ ≤ R}] z) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun y : E × WeakNormSpace d ↦ ‖y.1 - z.1‖ * R)
      (𝓝[{y | ‖y.2.val‖ ≤ R}] z) (𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    · have : Tendsto (fun y : E × WeakNormSpace d ↦ ‖y.1 - z.1‖) (𝓝 z) (𝓝 0) := by
        have h := ((continuous_fst.sub continuous_const).norm.tendsto z :
          Tendsto (fun y : E × WeakNormSpace d ↦ ‖y.1 - z.1‖) (𝓝 z) (𝓝 ‖z.1 - z.1‖))
        simpa using h
      simpa using (this.mono_left nhdsWithin_le_nhds).mul_const R
  have := h1.add h2
  simp only [zero_add] at this
  refine this.congr' (Eventually.of_forall fun y ↦ ?_)
  simp [inner_sub_left]

variable [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

/-- The identity `E_ϖ → E` is Borel. -/
theorem WeakNormData.measurable_val : Measurable (WeakNormSpace.val : WeakNormSpace d → E) := by
  have he : (d.measurableEquiv.symm : WeakNormSpace d → E) = WeakNormSpace.val := by
    funext w
    exact congrArg WeakNormSpace.val (d.measurableEquiv.apply_symm_apply w)
  rw [← he]
  exact d.measurableEquiv.symm.measurable

/-- **Lemma 5.2.4**: if `μₙ → μ` narrowly in `P(E × E_ϖ)`, the moments (5.2.15) are bounded and one
of the two marginal families has uniformly integrable moments, then
`∫ ⟪x₁, x₂⟫ dμₙ → ∫ ⟪x₁, x₂⟫ dμ`. -/
theorem WeakNormData.tendsto_integral_inner
    {μ : ProbabilityMeasure (E × WeakNormSpace d)}
    {μs : ℕ → ProbabilityMeasure (E × WeakNormSpace d)} (hμ : Tendsto μs atTop (𝓝 μ))
    {p q : ℝ} (hpq : p.HolderConjugate q) {C : ℝ≥0∞} (hC : C ≠ ∞)
    (hbd : ∀ n, ∫⁻ z, ‖z.1‖ₑ ^ p + ‖z.2.val‖ₑ ^ q ∂(μs n : Measure (E × WeakNormSpace d)) ≤ C)
    (hUI : UnifIntegrableWRT (fun z : E × WeakNormSpace d ↦ ‖z.1‖ₑ ^ p)
        (range fun n ↦ (μs n : Measure (E × WeakNormSpace d))) ∨
      UnifIntegrableWRT (fun z : E × WeakNormSpace d ↦ ‖z.2.val‖ₑ ^ q)
        (range fun n ↦ (μs n : Measure (E × WeakNormSpace d)))) :
    Integrable (fun z : E × WeakNormSpace d ↦ ⟪z.1, z.2.val⟫) (μ : Measure _) ∧
      (∀ n, Integrable (fun z : E × WeakNormSpace d ↦ ⟪z.1, z.2.val⟫) (μs n : Measure _)) ∧
      Tendsto (fun n ↦ ∫ z, ⟪z.1, z.2.val⟫ ∂(μs n : Measure (E × WeakNormSpace d))) atTop
        (𝓝 (∫ z, ⟪z.1, z.2.val⟫ ∂(μ : Measure (E × WeakNormSpace d)))) := by
  set K := range fun n ↦ (μs n : Measure (E × WeakNormSpace d)) with hK
  have hv : Measurable fun z : E × WeakNormSpace d ↦ z.2.val := d.measurable_val.comp measurable_snd
  have ha : Measurable fun z : E × WeakNormSpace d ↦ ‖z.1‖ₑ := measurable_fst.enorm
  have hb : Measurable fun z : E × WeakNormSpace d ↦ ‖z.2.val‖ₑ := hv.enorm
  have hfm : Measurable fun z : E × WeakNormSpace d ↦ ⟪z.1, z.2.val⟫ :=
    continuous_inner.measurable.comp (measurable_fst.prodMk hv)
  have hpC : ∀ ν ∈ K, ∫⁻ z, ‖z.1‖ₑ ^ p ∂ν ≤ C := by
    rintro _ ⟨n, rfl⟩
    exact (lintegral_mono fun z ↦ le_self_add).trans (hbd n)
  have hqC : ∀ ν ∈ K, ∫⁻ z, ‖z.2.val‖ₑ ^ q ∂ν ≤ C := by
    rintro _ ⟨n, rfl⟩
    exact (lintegral_mono fun z ↦ le_add_self).trans (hbd n)
  have hab : UnifIntegrableWRT (fun z : E × WeakNormSpace d ↦ ‖z.1‖ₑ * ‖z.2.val‖ₑ) K := by
    rcases hUI with h | h
    · exact (unifIntegrableWRT_mul hb ha hpq.symm hC hqC h).mono_fun fun z ↦ (mul_comm _ _).le
    · exact unifIntegrableWRT_mul ha hb hpq hC hpC h
  have hUIf : UnifIntegrableWRT (fun z : E × WeakNormSpace d ↦ ‖⟪z.1, z.2.val⟫‖ₑ) K :=
    hab.mono_fun fun z ↦ by
      simp only [enorm_eq_nnnorm]
      exact_mod_cast nnnorm_inner_le_nnnorm z.1 z.2.val
  refine tendsto_integral_of_continuousOn hμ hfm hUIf fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδC⟩ := ENNReal.exists_nnreal_pos_mul_lt hC hε.ne'
  set R : ℝ≥0 := δ⁻¹ ^ (1 / q) with hR
  have hq : 0 < q := hpq.symm.pos
  have hRq : (R : ℝ≥0∞) ^ q = ((δ⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [hR, ENNReal.coe_rpow_of_nonneg _ (by positivity), ← ENNReal.rpow_mul,
      one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  refine ⟨{z | ‖z.2.val‖ ≤ R}, ?_, d.continuousOn_inner R, ?_⟩
  · have : IsClosed {w : WeakNormSpace d | ‖w.val‖ ≤ R} := by
      rw [d.setOf_norm_val_le_eq]; exact d.isClosed_closedBall_weakNorm 0 R
    exact this.preimage continuous_snd
  · refine lt_of_le_of_lt (Filter.limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun n ↦ ?_)) (?_ : C * δ < ε)
    · have hsub : {z : E × WeakNormSpace d | ‖z.2.val‖ ≤ R}ᶜ ⊆
          {z : E × WeakNormSpace d | (R : ℝ≥0∞) ^ q ≤ ‖z.2.val‖ₑ ^ q} := by
        intro z hz
        simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hz
        simp only [mem_ofPred_eq]
        refine ENNReal.rpow_le_rpow ?_ hq.le
        rw [enorm_eq_nnnorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
        exact hz.le
      calc (μs n : Measure _) {z : E × WeakNormSpace d | ‖z.2.val‖ ≤ R}ᶜ
          ≤ (μs n : Measure _) {z : E × WeakNormSpace d | (R : ℝ≥0∞) ^ q ≤ ‖z.2.val‖ₑ ^ q} :=
            measure_mono hsub
        _ ≤ (∫⁻ z : E × WeakNormSpace d, ‖z.2.val‖ₑ ^ q ∂(μs n : Measure _)) / (R : ℝ≥0∞) ^ q :=
          meas_ge_le_lintegral_div (ε := (R : ℝ≥0∞) ^ q) (hb.pow_const q).aemeasurable (by
            rw [hRq]; exact ENNReal.coe_ne_zero.2 (inv_ne_zero hδ.ne')) (by
            rw [hRq]; exact ENNReal.coe_ne_top)
        _ ≤ C / (R : ℝ≥0∞) ^ q := by gcongr; exact hqC _ ⟨n, rfl⟩
        _ = C * δ := by
          rw [hRq, div_eq_mul_inv, ENNReal.coe_inv hδ.ne', inv_inv]
    · rwa [mul_comm]

end Inner

end GradientFlows
