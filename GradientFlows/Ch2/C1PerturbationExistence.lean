module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 2.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch1.C1Perturbation
public import GradientFlows.Ch1.DoublyNonlinear
public import GradientFlows.Ch2.ConvexExistence
public import GradientFlows.Ch2.HilbertDerivative

/-!
# AGS Theorem 2.3.7: existence for `C¹` perturbations of convex functionals

Formalises `AGS-2.3.7` (Theorem 2.3.7, p. 48) for every real `p > 1` on any real Banach space `B`:
if `φ = φ₁ + φ₂` with `φ₁ : B → (-∞, +∞]` convex, lower semicontinuous, `NeverBot`, and
`φ₂ : B → ℝ` of class `C¹`, satisfying coercivity (2.1.2b) and strong compactness of bounded
sublevels (2.1.3b), then for every `u₀ ∈ D(φ)`:

1. `GMM(Φ; u₀)` is nonempty, with a curve `u` satisfying `u 0 = u₀` and `u(0+) = u₀`;
2. every `u ∈ GMM(Φ; u₀)` with `u 0 = u₀` is a `p`-curve of maximal slope for `φ` with respect to
   `|∂φ| = ‖∂°φ‖_*` and satisfies the energy identity `φ(u(T)) + ∫_0^T |u'|^p = φ(u₀)` for all
   `T > 0`;
3. if `u` is a.e. differentiable on `(0, ∞)` (automatic when `[FiniteDimensional ℝ B]`, or under
   the Radon–Nikodým property of AGS Example 2.3.5), then `u` solves the doubly nonlinear
   differential inclusion `∅ ≠ -∂°φ(u(t)) ⊆ J_p(u'(t))` a.e. on `(0, ∞)` (AGS (2.3.11)) and
   satisfies `φ(u(T)) + ∫_0^T ‖u'(t)‖^p dt = φ(u₀)` for all `T > 0` (AGS (2.3.12));
4. along every realising sequence of discrete solutions, the energies converge pointwise (2.3.6),
   the discrete speeds converge in `L^p_loc` (2.3.8), and the discrete slopes converge in `L^q_loc`
   (2.3.7).

Unlike the printed Lemma 2.3.6 (which requires separability for a general weak topology `σ`),
norm-lower semicontinuity of `|∂(φ₁ + φ₂)|` holds on *every* real normed space by
`lowerSemicontinuous_metricSlope_add_c1` (Corollary 1.4.5), so no separability assumption on `B` is
needed here.

## Main theorems
* `GradientFlows.isClosed_frechetSubdiff_weakDual_add_hasFDerivAt` — weak*-closedness of
  `∂(φ₁ + φ₂)(v)`.
* `GradientFlows.relaxedSlope_self_eq_metricSlope_add_c1` — `|∂⁻(φ₁ + φ₂)| = |∂(φ₁ + φ₂)|`
  for the norm topology on any real normed space.
* `GradientFlows.IsGMM.doublyNonlinear_of_c1Perturbation` — characterization of every
  `u ∈ GMM(Φ; u₀)` with `u 0 = u₀` (maximal slope, (2.3.11), and (2.3.12)).
* `GradientFlows.tendsto_energy_speed_slope_of_c1Perturbation` — whole-sequence `(2.3.6)–(2.3.8)`.
* `GradientFlows.exists_doublyNonlinear_of_c1Perturbation` — **AGS Theorem 2.3.7** (every `p > 1`,
  general Banach space `B`).
* `GradientFlows.exists_doublyNonlinear_of_c1Perturbation_finDim` — unconditional
  finite-dimensional specialisation (no a.e. differentiability hypothesis needed).
* `GradientFlows.exists_hilbertGradientFlow_of_c1Perturbation` — Hilbert-space `p = 2`
  specialisation (`u'(t) = -∂°φ(u(t))` a.e. on `(0, ∞)`).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

/-- `φ₁ + φ₂` never takes the value `⊥` when `NeverBot φ₁`. -/
theorem neverBot_add_coe {X : Type*} {φ₁ : X → EReal} (hnb : NeverBot φ₁) (φ₂ : X → ℝ) :
    NeverBot (fun x => φ₁ x + (φ₂ x : EReal)) := by
  intro x hbot
  change φ₁ x + (φ₂ x : EReal) = ⊥ at hbot
  have h1 := hnb x
  induction h : φ₁ x with
  | bot => exact h1 h
  | coe a =>
    rw [h, ← EReal.coe_add] at hbot
    exact EReal.coe_ne_bot _ hbot
  | top =>
    rw [h, EReal.top_add_coe] at hbot
    exact top_ne_bot hbot

/-- Adding a continuous real-valued function to a lower semicontinuous `NeverBot` functional
preserves lower semicontinuity. -/
theorem lowerSemicontinuous_add_coe {X : Type*} [TopologicalSpace X] {φ₁ : X → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁) {φ₂ : X → ℝ} (hφ₂ : Continuous φ₂) :
    LowerSemicontinuous (fun x => φ₁ x + (φ₂ x : EReal)) := by
  intro x₀ c hc
  induction c with
  | bot =>
    exact Eventually.of_forall fun x => bot_lt_iff_ne_bot.2 (neverBot_add_coe hnb φ₂ x)
  | top => exact absurd hc (not_lt.2 le_top)
  | coe r =>
    change (r : EReal) < φ₁ x₀ + (φ₂ x₀ : EReal) at hc
    have hlt : ((r - φ₂ x₀ : ℝ) : EReal) < φ₁ x₀ := by
      have hnb0 := hnb x₀
      induction h : φ₁ x₀ with
      | bot => exact absurd h hnb0
      | top => exact EReal.coe_lt_top _
      | coe a =>
        rw [h, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hc
        rw [EReal.coe_lt_coe_iff]
        linarith
    obtain ⟨M, hM1, hM2⟩ := EReal.exists_between_coe_real hlt
    rw [EReal.coe_lt_coe_iff] at hM1
    filter_upwards [hlsc x₀ (M : EReal) hM2,
      hφ₂.continuousAt.eventually
        (lt_mem_nhds (show φ₂ x₀ - (M - (r - φ₂ x₀)) < φ₂ x₀ by linarith))]
      with x hx₁ hx₂
    change (M : EReal) < φ₁ x at hx₁
    change (r : EReal) < φ₁ x + (φ₂ x : EReal)
    have hnbx := hnb x
    induction h : φ₁ x with
    | bot => exact absurd h hnbx
    | top => rw [EReal.top_add_coe]; exact EReal.coe_lt_top _
    | coe a =>
      rw [h, EReal.coe_lt_coe_iff] at hx₁
      rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith

section Helpers

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- For `φ₁` convex with `NeverBot φ₁` and `φ₂` Fréchet differentiable at `v`, the Fréchet
subdifferential `∂(φ₁ + φ₂)(v)` is weak*-closed in `WeakDual ℝ B`. -/
theorem isClosed_frechetSubdiff_weakDual_add_hasFDerivAt {φ₁ : B → EReal} (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} {D : StrongDual ℝ B} {v : B} (hD : HasFDerivAt φ₂ D v) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
      frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v) := by
  let Dw : WeakDual ℝ B := (WeakDual.toStrongDual (𝕜 := ℝ) (E := B)).symm D
  have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
      frechetSubdiff (fun x => φ₁ x + (φ₂ x : EReal)) v =
      (fun ξw : WeakDual ℝ B => ξw - Dw) ⁻¹'
        ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹' frechetSubdiff φ₁ v) := by
    ext ξw
    simp only [mem_preimage]
    rw [mem_frechetSubdiff_add_hasFDerivAt_iff hnb hD]
    have hmap : WeakDual.toStrongDual (𝕜 := ℝ) (E := B) (ξw - Dw) =
        WeakDual.toStrongDual (𝕜 := ℝ) (E := B) ξw - D := by
      simp [Dw]
    rw [hmap]
  rw [heq]
  exact (isClosed_frechetSubdiff_weakDual hnb hconv v).preimage
    (continuous_id.sub continuous_const)

/-- For `φ = φ₁ + φ₂` with `φ₁` convex, lsc, `NeverBot` and `φ₂ ∈ C¹`, the norm-topology relaxed
slope coincides with the local metric slope on every real normed space:
`|∂⁻(φ₁ + φ₂)| = |∂(φ₁ + φ₂)|`. -/
theorem relaxedSlope_self_eq_metricSlope_add_c1 {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂) :
    relaxedSlope inferInstance (fun x => φ₁ x + (φ₂ x : EReal)) =
      metricSlope (fun x => φ₁ x + (φ₂ x : EReal)) := by
  have hnb' := neverBot_add_coe hnb φ₂
  have hms_lsc := lowerSemicontinuous_metricSlope_add_c1 hlsc hnb hconv hφ₂
  refine relaxedSlope_eq_metricSlope_of_seqLSC hnb' fun v x hv _ => ?_
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((hv.eventually (hms_lsc x c hc)).mono fun _ h => h.le)

/-- Simplifying the `(p, q)` energy identity `(2.3.9)` to the speed energy identity
`φ(u(T)) + ∫_0^T |u'|^p = φ(u₀)` for a `p`-curve of maximal slope with respect to a strong upper
gradient `g`. -/
theorem energy_identity_speed_of_isCurveOfMaximalSlope {X : Type*} [MetricSpace X]
    {φ : X → EReal} {g : X → ℝ≥0∞} {p : ℝ} (hp : 1 < p) (hnb : NeverBot φ)
    (hg : IsStrongUpperGradient φ g) {u : ℝ → X}
    (hcurve : IsCurveOfMaximalSlope p φ g u (Ioi 0)) {u₀ : X} {T : ℝ}
    (hid : φ (u T) + ((∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
      g (u r) ^ p.conjExponent / ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀) :
    φ (u T) + ((∫⁻ r in Ioc 0 T, metricDeriv u r ^ p : ℝ≥0∞) : EReal) = φ u₀ := by
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hp0 : 0 < p := hpq.pos
  have hq0 : 0 < q := hpq.symm.pos
  have hinv : (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp0.le) (inv_nonneg.2 hq0.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  obtain ⟨_, _, _, hae⟩ := hcurve.ae_eq isOpen_Ioi ordConnected_Ioi hp (hg.isWeakUpperGradient hnb)
  have hcongr : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
      g (u r) ^ q / ENNReal.ofReal q) = ∫⁻ r in Ioc 0 T, metricDeriv u r ^ p := by
    refine lintegral_congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with r hr hrIoc
    rw [← (hr hrIoc.1).1, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hinv, mul_one]
  rwa [hcongr] at hid

/-- Rewriting `∫_0^T |u'|^p` as `∫_0^T ‖u'‖^p` when `u : ℝ → B` is a.e. differentiable on `(0, ∞)`. -/
theorem lintegral_metricDeriv_rpow_eq_norm_deriv {p : ℝ} (hp0 : 0 ≤ p) {u : ℝ → B}
    (hdu : ∀ᵐ t, t ∈ Ioi 0 → DifferentiableAt ℝ u t) (T : ℝ) :
    ∫⁻ r in Ioc 0 T, metricDeriv u r ^ p =
      ∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ p) := by
  refine lintegral_congr_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hdu] with r hr hrIoc
  rw [metricDeriv_eq_ofReal_norm_deriv (hr hrIoc.1).hasDerivAt,
    ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0]

/-- On a finite-dimensional real normed space, any curve which is `AC^p` on every `[0, T]` is
a.e. differentiable on `(0, ∞)`. -/
theorem ae_differentiableAt_Ioi_of_isACp_finDim [FiniteDimensional ℝ B] {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {u : ℝ → B} (hac : ∀ T : ℝ, IsACp p u (Icc 0 T)) :
    ∀ᵐ t, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ u t := by
  have hall : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) → DifferentiableAt ℝ u t := by
    intro n
    have hdiff := (ae_restrict_iff' measurableSet_Icc).1
      ((hac (n + 1 : ℕ)).ae_differentiableAt ordConnected_Icc hp1)
    exact hdiff
  filter_upwards [ae_all_iff.2 hall] with t ht htpos
  obtain ⟨n, hn⟩ := exists_nat_gt t
  have hmem : t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) := ⟨htpos.le, by push_cast; linarith⟩
  exact ht n hmem

end Helpers

section Theorem237

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- **AGS Theorem 2.3.7 (characterization of GMMs, every real `p > 1`):**
let `φ = φ₁ + φ₂` on a real Banach space `B`, with `φ₁` convex, lower semicontinuous, `NeverBot`,
and `φ₂ ∈ C¹`, satisfying coercivity (2.1.2b) and strong compactness of bounded sublevels (2.1.3b).
Then every `u ∈ GMM(Φ; u₀)` with `u₀ ∈ D(φ)` and `u 0 = u₀`:
1. is a `p`-curve of maximal slope for `φ` on `(0, ∞)` with respect to `|∂φ| = ‖∂°φ‖_*`;
2. satisfies `u T ∈ D(φ)`, the `(p, q)` energy identity `(2.3.9)`, and the simplified energy
   identity `φ(u(T)) + ∫_0^T |u'|^p = φ(u₀)` for every `T > 0`;
3. if `u` is a.e. differentiable on `(0, ∞)`, solves the doubly nonlinear inclusion `(2.3.11)`
   (`∅ ≠ -∂°φ(u(t)) ⊆ J_p(u'(t))` a.e. on `(0, ∞)`) and satisfies `(2.3.12)`
   (`φ(u(T)) + ∫_0^T ‖u'(t)‖^p dt = φ(u₀)` for all `T > 0`). -/
theorem IsGMM.doublyNonlinear_of_c1Perturbation {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) p)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : B} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal)))
    {u : ℝ → B} (hgmm : IsGMM inferInstance (fun x => φ₁ x + (φ₂ x : EReal)) p u₀ u)
    (hu0 : u 0 = u₀) :
    let φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u (Ioi 0) ∧
      (∀ T, 0 < T → u T ∈ dom φ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (metricSlope φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, metricDeriv u r ^ p : ℝ≥0∞) : EReal) = φ u₀) ∧
      ((∀ᵐ t, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ u t) →
        (∀ᵐ t, t ∈ Ioi (0 : ℝ) → (minimalSection φ (u t)).Nonempty ∧
          ∀ ξ ∈ minimalSection φ (u t), -ξ ∈ dualityMap p (deriv u t)) ∧
        (∀ T, 0 < T →
          φ (u T) + ((∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ p) : ℝ≥0∞) : EReal) =
            φ u₀)) := by
  intro φ
  have hnb' : NeverBot φ := neverBot_add_coe hnb φ₂
  have hlsc' : LowerSemicontinuous φ := lowerSemicontinuous_add_coe hlsc hnb hφ₂.continuous
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hlsc' x c hc)).mono fun _ h => h.le)
  have hrel : relaxedSlope inferInstance φ = metricSlope φ :=
    relaxedSlope_self_eq_metricSlope_add_c1 hlsc hnb hconv hφ₂
  have hms_sub : metricSlope φ = subdiffNorm φ := by
    ext x; exact metricSlope_add_c1_eq_subdiffNorm hnb hconv hφ₂ x
  have hg_ms : IsStrongUpperGradient φ (fun x => (metricSlope φ x).toENNReal) :=
    isStrongUpperGradient_metricSlope_add_c1 hlsc hnb hconv hφ₂
  have hg_rel : IsStrongUpperGradient φ (fun x => (relaxedSlope inferInstance φ x).toENNReal) := by
    rwa [hrel]
  obtain ⟨hcurve, hid⟩ :=
    hgmm.isCurveOfMaximalSlope isCompatibleTopology_self hp hls hco hc hu₀ hu0 hg_rel
  rw [hrel] at hcurve hid
  have hcurve_sub : IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u (Ioi 0) := by
    simpa only [hms_sub] using hcurve
  have hspeed : ∀ T, 0 < T → u T ∈ dom φ ∧
      φ (u T) + ((∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ p.conjExponent /
          ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ ∧
      φ (u T) + ((∫⁻ r in Ioc 0 T, metricDeriv u r ^ p : ℝ≥0∞) : EReal) = φ u₀ := by
    intro T hT
    obtain ⟨hdomT, hidT⟩ := hid T hT
    exact ⟨hdomT, hidT, energy_identity_speed_of_isCurveOfMaximalSlope hp hnb' hg_ms hcurve hidT⟩
  have hwc : ∀ x : B, IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := B)) ⁻¹'
      frechetSubdiff φ x) := fun x =>
    isClosed_frechetSubdiff_weakDual_add_hasFDerivAt hnb hconv
      ((hφ₂.differentiable one_ne_zero x).hasFDerivAt)
  refine ⟨hcurve, hcurve_sub, hspeed, fun hdu => ⟨?_, fun T hT => ?_⟩⟩
  · exact hcurve_sub.neg_minimalSection_subset_dualityMap isOpen_Ioi hp hnb' hwc hdu
  · rw [← lintegral_metricDeriv_rpow_eq_norm_deriv (by linarith) hdu T]
    exact (hspeed T hT).2.2

/-- **AGS Theorem 2.3.7, whole-sequence convergence `(2.3.6)–(2.3.8)`:**
along every sequence of discrete solutions realising `u ∈ GMM(Φ; u₀)` with `u 0 = u₀` for
`φ = φ₁ + φ₂`, the energies converge pointwise at every `t ≥ 0`, the discrete speeds converge to
`|u'|` in `L^p(0, T)`, and the discrete slopes converge to `|∂φ|(u)` in `L^q(0, T)`. -/
theorem tendsto_energy_speed_slope_of_c1Perturbation {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) p)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : B} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal))) {u : ℝ → B}
    {P : ℕ → Partition} {U : ℕ → ℕ → B}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution (fun x => φ₁ x + (φ₂ x : EReal)) p (P k) (U k))
    (hen : Tendsto (fun k => φ₁ (U k 0) + (φ₂ (U k 0) : EReal)) atTop
      (𝓝 (φ₁ u₀ + (φ₂ u₀ : EReal))))
    (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv_u : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (𝓝 (u t)))
    (hu0 : u 0 = u₀) :
    let φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    (∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t)))) ∧
      (∀ T, 0 < T →
        Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ p)
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
          (metricSlope φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0)) := by
  intro φ
  have hlsc' : LowerSemicontinuous φ := lowerSemicontinuous_add_coe hlsc hnb hφ₂.continuous
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hlsc' x c hc)).mono fun _ h => h.le)
  have hrel : relaxedSlope inferInstance φ = metricSlope φ :=
    relaxedSlope_self_eq_metricSlope_add_c1 hlsc hnb hconv hφ₂
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope inferInstance φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_add_c1 hlsc hnb hconv hφ₂
  refine ⟨tendsto_energy_of_seq isCompatibleTopology_self hp hls hco hc hu₀ hmesh hU hen hC
      hconv_u hu0 hg, fun T hT => ?_⟩
  have hst := tendsto_integral_speed_and_slope_of_seq isCompatibleTopology_self hp hls hco hc hu₀
    hmesh hU hen hC hconv_u hu0 hg hT
  simpa only [hrel] using hst

/-- **AGS Theorem 2.3.7 (existence for `C¹` perturbations of convex functionals, p. 48):**
for every real `p > 1`, every real Banach space `B`, and `φ = φ₁ + φ₂` with `φ₁` convex, lsc,
`NeverBot`, `φ₂ ∈ C¹`, coercive (2.1.2b) and with strongly compact bounded sublevels (2.1.3b),
every `u₀ ∈ D(φ)` is the initial datum of a curve `u ∈ GMM(Φ; u₀)` with `u 0 = u₀`,
`u(0+) = u₀`, locally `AC^p`, which is a `p`-curve of maximal slope for `|∂φ| = ‖∂°φ‖_*`,
satisfies the energy identity `φ(u(T)) + ∫_0^T |u'|^p = φ(u₀)`, and (whenever `u` is a.e.
differentiable on `(0, ∞)`) solves `(2.3.11)` and `(2.3.12)`. -/
theorem exists_doublyNonlinear_of_c1Perturbation {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) p)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : B} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal))) :
    let φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    ∃ u : ℝ → B, u 0 = u₀ ∧ IsGMM inferInstance φ p u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) ∧
      IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      IsCurveOfMaximalSlope p φ (fun x => (subdiffNorm φ x).toENNReal) u (Ioi 0) ∧
      (∀ T, 0 < T → u T ∈ dom φ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, metricDeriv u r ^ p : ℝ≥0∞) : EReal) = φ u₀) ∧
      ((∀ᵐ t, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ u t) →
        (∀ᵐ t, t ∈ Ioi (0 : ℝ) → (minimalSection φ (u t)).Nonempty ∧
          ∀ ξ ∈ minimalSection φ (u t), -ξ ∈ dualityMap p (deriv u t)) ∧
        (∀ T, 0 < T →
          φ (u T) + ((∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ p) : ℝ≥0∞) : EReal) =
            φ u₀)) := by
  intro φ
  have hlsc' : LowerSemicontinuous φ := lowerSemicontinuous_add_coe hlsc hnb hφ₂.continuous
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hlsc' x c hc)).mono fun _ h => h.le)
  obtain ⟨u, hu0, hgmm, hac⟩ :=
    exists_isGMM_of_mem_dom isCompatibleTopology_self hp hls hco hc hu₀
  have hcont0 : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) := by
    have hcont : ContinuousOn u (Icc 0 1) := (hac 1).continuousOn ordConnected_Icc Fact.out
    have h1 : Tendsto u (𝓝[Icc 0 1] (0 : ℝ)) (𝓝 u₀) := by
      rw [← hu0]; exact hcont 0 (left_mem_Icc.2 zero_le_one)
    refine h1.mono_left (nhdsWithin_le_iff.2 ?_)
    have hmem : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    exact mem_of_superset hmem Ioo_subset_Icc_self
  obtain ⟨hcurve_ms, hcurve_sub, hspeed, hdiff⟩ :=
    hgmm.doublyNonlinear_of_c1Perturbation hlsc hnb hconv hφ₂ hp hco hc hu₀ hu0
  exact ⟨u, hu0, hgmm, hac, hcont0, hcurve_ms, hcurve_sub,
    fun T hT => ⟨(hspeed T hT).1, (hspeed T hT).2.2⟩, hdiff⟩

/-- **AGS Theorem 2.3.7 (unconditional finite-dimensional specialisation):**
when `[FiniteDimensional ℝ B]`, a.e. differentiability of `u` is automatic, so every `u₀ ∈ D(φ)`
admits a `p`-GMM solving `(2.3.11)` and `(2.3.12)` unconditionally. -/
theorem exists_doublyNonlinear_of_c1Perturbation_finDim [FiniteDimensional ℝ B] {φ₁ : B → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : B → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) p)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : B} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal))) :
    let φ : B → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    ∃ u : ℝ → B, u 0 = u₀ ∧ IsGMM inferInstance φ p u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) ∧
      (∀ᵐ t, t ∈ Ioi (0 : ℝ) → (minimalSection φ (u t)).Nonempty ∧
        ∀ ξ ∈ minimalSection φ (u t), -ξ ∈ dualityMap p (deriv u t)) ∧
      (∀ T, 0 < T → u T ∈ dom φ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ p) : ℝ≥0∞) : EReal) =
          φ u₀) := by
  intro φ
  obtain ⟨u, hu0, hgmm, hac, hcont0, -, -, hspeed, hdiff⟩ :=
    exists_doublyNonlinear_of_c1Perturbation hlsc hnb hconv hφ₂ hp hco hc hu₀
  have hdu := ae_differentiableAt_Ioi_of_isACp_finDim Fact.out hac
  obtain ⟨hincl, hid⟩ := hdiff hdu
  exact ⟨u, hu0, hgmm, hac, hcont0, hincl, fun T hT => ⟨(hspeed T hT).1, hid T hT⟩⟩

end Theorem237

section HilbertSpecialisation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **AGS Theorem 2.3.7 in any real Hilbert space (`p = 2`, unconditional):**
in any real Hilbert space `H` (with no separability, finite-dimensionality, or a.e.-differentiability
assumption), every `u ∈ GMM(Φ; u₀)` with `u 0 = u₀` solves the gradient-flow equation
`u'(t) = -∂°φ(u(t))` a.e. on `(0, ∞)` (with `∂°φ(u(t))` nonempty and a singleton) and satisfies
`φ(u(T)) + ∫_0^T ‖u'(t)‖² dt = φ(u₀)` for all `T > 0`. -/
theorem IsGMM.hilbertGradientFlow_of_c1Perturbation {φ₁ : H → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : H → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) 2)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : H} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal)))
    {u : ℝ → H} (hgmm : IsGMM inferInstance (fun x => φ₁ x + (φ₂ x : EReal)) 2 u₀ u)
    (hu0 : u 0 = u₀) :
    let φ : H → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    (∀ᵐ t, t ∈ Ioi (0 : ℝ) → (minimalSection φ (u t)).Nonempty ∧
      ∀ ξ ∈ minimalSection φ (u t),
        deriv u t = -(InnerProductSpace.toDual ℝ H).symm ξ) ∧
      (∀ T, 0 < T → u T ∈ dom φ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ (2 : ℝ)) : ℝ≥0∞) : EReal) =
          φ u₀) := by
  intro φ
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hnb' : NeverBot φ := neverBot_add_coe hnb φ₂
  obtain ⟨-, hcurve_sub, hspeed, hdiff⟩ :=
    hgmm.doublyNonlinear_of_c1Perturbation hlsc hnb hconv hφ₂ (by norm_num : (1 : ℝ) < 2)
      hco hc hu₀ hu0
  have hdu : ∀ᵐ t, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ u t := by
    have hall : ∀ q : ℚ × ℚ, ∀ᵐ t, Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ Ioi (0 : ℝ) →
        t ∈ Icc (q.1 : ℝ) (q.2 : ℝ) → DifferentiableAt ℝ u t := by
      rintro ⟨q₁, q₂⟩
      by_cases hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ Ioi (0 : ℝ)
      · by_cases hle : (q₁ : ℝ) ≤ (q₂ : ℝ)
        · have hac : IsACp 1 u (Icc (q₁ : ℝ) (q₂ : ℝ)) :=
            hcurve_sub.1 (hsub (left_mem_Icc.2 hle)) (hsub (right_mem_Icc.2 hle))
          have hdiff_q := (ae_restrict_iff' measurableSet_Icc).1 hac.ae_differentiableAt_Icc_hilbert
          filter_upwards [hdiff_q] with t ht _ htIcc using ht htIcc
        · filter_upwards with t _ htIcc
          exact absurd (htIcc.1.trans htIcc.2) hle
      · filter_upwards with t hsub'
        exact absurd hsub' hsub
    filter_upwards [ae_all_iff.2 hall] with t ht htI
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioi.mem_nhds htI)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ Ioi (0 : ℝ) := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ht (q₁, q₂) hsub ⟨hq₁_hi.le, hq₂_lo.le⟩
  exact ⟨hcurve_sub.hilbert_gradient_flow_unconditional isOpen_Ioi hnb',
    fun T hT => ⟨(hspeed T hT).1, (hdiff hdu).2 T hT⟩⟩

/-- **AGS Theorem 2.3.7 in any real Hilbert space (`p = 2`, unconditional existence):**
in any real Hilbert space `H` (no separability, finite-dimensionality, or a.e.-differentiability
assumption), every `u₀ ∈ D(φ)` admits a `2`-GMM `u` with `u 0 = u₀`, `u(0+) = u₀`, solving the
gradient-flow equation `u'(t) = -∂°φ(u(t))` a.e. on `(0, ∞)` (with `∂°φ(u(t))` nonempty and a
singleton) and satisfying `φ(u(T)) + ∫_0^T ‖u'(t)‖² dt = φ(u₀)` for all `T > 0`. -/
theorem exists_hilbertGradientFlow_of_c1Perturbation {φ₁ : H → EReal}
    (hlsc : LowerSemicontinuous φ₁) (hnb : NeverBot φ₁)
    (hconv : ConvexOn ℝ (dom φ₁) (fun x => (φ₁ x).toReal))
    {φ₂ : H → ℝ} (hφ₂ : ContDiff ℝ 1 φ₂)
    (hco : IsCoercive (fun x => φ₁ x + (φ₂ x : EReal)) 2)
    (hc : SeqCompactBoundedSublevels inferInstance (fun x => φ₁ x + (φ₂ x : EReal)))
    {u₀ : H} (hu₀ : u₀ ∈ dom (fun x => φ₁ x + (φ₂ x : EReal))) :
    let φ : H → EReal := fun x => φ₁ x + (φ₂ x : EReal)
    ∃ u : ℝ → H, u 0 = u₀ ∧ IsGMM inferInstance φ 2 u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal 2) u (Icc 0 T)) ∧
      Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 u₀) ∧
      (∀ᵐ t, t ∈ Ioi (0 : ℝ) → (minimalSection φ (u t)).Nonempty ∧
        ∀ ξ ∈ minimalSection φ (u t),
          deriv u t = -(InnerProductSpace.toDual ℝ H).symm ξ) ∧
      (∀ T, 0 < T → u T ∈ dom φ ∧
        φ (u T) + ((∫⁻ r in Ioc 0 T, ENNReal.ofReal (‖deriv u r‖ ^ (2 : ℝ)) : ℝ≥0∞) : EReal) =
          φ u₀) := by
  intro φ
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  obtain ⟨u, hu0, hgmm, hac, hcont0, -, -, -, -⟩ :=
    exists_doublyNonlinear_of_c1Perturbation hlsc hnb hconv hφ₂ (by norm_num : (1 : ℝ) < 2)
      hco hc hu₀
  obtain ⟨hflow, hid⟩ :=
    hgmm.hilbertGradientFlow_of_c1Perturbation hlsc hnb hconv hφ₂ hco hc hu₀ hu0
  exact ⟨u, hu0, hgmm, hac, hcont0, hflow, hid⟩

end HilbertSpecialisation

end GradientFlows
