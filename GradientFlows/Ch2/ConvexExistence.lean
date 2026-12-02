module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapters 2 & 3.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import GradientFlows.Ch2.ConvexRegularity
public import GradientFlows.Ch2.StrongLimits

/-!
# AGS Corollaries 2.4.11–2.4.12 and end-to-end Theorem 2.4.15 for generalized minimizing movements

Combines the convex-functional tools (`Ch2/ConvexFunctional.lean`, `Ch2/ConvexSlope.lean`,
`Ch2/ConvexRegularity.lean`) with the general GMM convergence machinery (`Ch2/GMMLimit.lean`,
`Ch2/LimitEnergy.lean`):

* `GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric` and
  `GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric_p` —
  **AGS Corollary 2.4.11** (existence of curves of maximal slope for `|∂φ|` under Assumption 2.4.5
  and metric compactness 2.1a,c; coercivity 2.1b is derived automatically via Lemma 2.4.8).
* `GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma` and
  `GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma_p` —
  **AGS Corollary 2.4.12** (same for a general compatible topology `σ` when `|∂φ|` is sequentially
  `σ`-lower semicontinuous on `d`-bounded sublevels).
* `GradientFlows.DiscreteSolutionLimit.limsup_lintegral_speed_rpow_le` — the norm-limsup estimate
  `limsup ∫_0^T |U_n'|^p ≤ ∫_0^T |∂⁻φ|(u)^q` (from AGS (2.3.7)–(2.3.8)) for every real `1 < p`.
* `GradientFlows.IsGMM.convex_regularity`, `GradientFlows.IsGMM.convex_regularity_metric`,
  `GradientFlows.IsGMM.convex_regularity_p`, `GradientFlows.IsGMM.convex_regularity_metric_p` —
  end-to-end **AGS Theorem 2.4.15** and **Remarks 2.4.16–2.4.17** stated directly for any
  `u ∈ GMM(Φ; u₀)` with `u 0 = u₀`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X]

/-! ### Helpers: coercivity from compactness + convexity, and relaxed slope identification -/

/-- Under `SeqLSCOnBounded σ φ`, `NeverBot φ`, and `SeqCompactBoundedSublevels σ φ`, any
`u₀ ∈ dom φ` satisfies the local lower bound (2.4.10) on the closed unit ball `closedBall u₀ 1`. -/
theorem exists_lower_bound_ball_of_compact {σ : TopologicalSpace X} {φ : X → EReal}
    (hls : SeqLSCOnBounded σ φ) (hnb : NeverBot φ) (hc : SeqCompactBoundedSublevels σ φ)
    (u₀ : X) :
    ∃ mStar : ℝ, ∀ v : X, dist v u₀ ≤ 1 → (mStar : EReal) ≤ φ v := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ v : X, dist v u₀ ≤ 1 ∧ φ v < ((-(n : ℝ) : ℝ) : EReal) :=
    fun n => hnot (-(n : ℝ))
  choose v hv_d hv_φ using hstep
  have hbdd : SeqBounded v := ⟨2, fun n m => by
    calc dist (v n) (v m) ≤ dist (v n) u₀ + dist u₀ (v m) := dist_triangle _ _ _
      _ = dist (v n) u₀ + dist (v m) u₀ := by rw [dist_comm u₀]
      _ ≤ 1 + 1 := add_le_add (hv_d n) (hv_d m)
      _ = 2 := by norm_num⟩
  have hsub : ∃ c : ℝ, ∀ n, φ (v n) ≤ c := ⟨0, fun n => (hv_φ n).le.trans (by
    rw [EReal.coe_le_coe_iff]; linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  obtain ⟨z, ψ, hψ_mono, hψ_lim⟩ := hc hbdd hsub
  have hbdd_ψ : SeqBounded (v ∘ ψ) := ⟨2, fun n m => by
    calc dist (v (ψ n)) (v (ψ m)) ≤ dist (v (ψ n)) u₀ + dist u₀ (v (ψ m)) := dist_triangle _ _ _
      _ = dist (v (ψ n)) u₀ + dist (v (ψ m)) u₀ := by rw [dist_comm u₀]
      _ ≤ 1 + 1 := add_le_add (hv_d _) (hv_d _)
      _ = 2 := by norm_num⟩
  have hl := hls hbdd_ψ hψ_lim
  have hbot : Filter.liminf (fun n => φ (v (ψ n))) atTop = ⊥ := by
    rw [eq_bot_iff]
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    rcases eq_or_ne c ⊤ with rfl | hctop
    · exact le_top
    · rcases eq_or_ne c ⊥ with rfl | hcbot
      · exact absurd hc (lt_irrefl _)
      · obtain ⟨N, hN⟩ := exists_nat_gt (-c.toReal)
        refine Filter.liminf_le_of_frequently_le ?_ (by isBoundedDefault)
        refine (Filter.eventually_ge_atTop N).frequently.mono fun n hn => ?_
        have hψn : N ≤ ψ n := hn.trans (hψ_mono.id_le n)
        have h1 : φ (v (ψ n)) < ((-(ψ n : ℝ) : ℝ) : EReal) := hv_φ (ψ n)
        have h2 : ((-(ψ n : ℝ) : ℝ) : EReal) ≤ c := by
          rw [← EReal.coe_toReal hctop hcbot, EReal.coe_le_coe_iff]
          have : (N : ℝ) ≤ (ψ n : ℝ) := Nat.cast_le.2 hψn
          linarith
        exact h1.le.trans h2
  change φ z ≤ Filter.liminf (fun n => φ (v (ψ n))) atTop at hl
  rw [hbot] at hl
  exact hnb z (le_bot_iff.1 hl)

/-- Coercivity (2.1b) for `p = 2` from Assumption 2.4.5 and Assumptions 2.1a,c (via Lemma 2.4.8). -/
theorem isCoercive_of_hasConvexMMFunctional_two {σ : TopologicalSpace X} {φ : X → EReal}
    {lam : ℝ} (hconv : HasConvexMMFunctional φ lam) (hls : SeqLSCOnBounded σ φ)
    (hnb : NeverBot φ) (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    IsCoercive φ 2 := by
  obtain ⟨mStar, hmStar⟩ := exists_lower_bound_ball_of_compact hls hnb hc u₀
  set τ : ℝ := 1 / (2 * max (-lam) 0 + 1)
  have hτpos : 0 < τ := by positivity
  have hτadm : 0 < 1 + lam * τ := by
    have hden : 0 < 2 * max (-lam) 0 + 1 := by positivity
    have hmul : lam * τ = lam / (2 * max (-lam) 0 + 1) := by dsimp only [τ]; ring
    rw [hmul, show (1 : ℝ) + lam / (2 * max (-lam) 0 + 1) =
      (2 * max (-lam) 0 + 1 + lam) / (2 * max (-lam) 0 + 1) by field_simp [hden.ne']]
    exact div_pos (by linarith [le_max_left (-lam) 0, le_max_right (-lam) 0]) hden
  exact ⟨τ, hτpos, u₀, hconv.bot_lt_moreauYosidaP_two hnb hu₀ zero_lt_one hmStar hτpos hτadm⟩

/-- Coercivity (2.1b) for every real `1 < p` from Assumption 2.4.5 with `λ = 0` and Assumptions
2.1a,c (via Lemma 2.4.8 / Remark 2.4.7). -/
theorem isCoercive_of_hasConvexMMFunctional_zero {σ : TopologicalSpace X} {φ : X → EReal}
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} (hp : 1 < p) (hls : SeqLSCOnBounded σ φ)
    (hnb : NeverBot φ) (hc : SeqCompactBoundedSublevels σ φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    IsCoercive φ p := by
  obtain ⟨mStar, hmStar⟩ := exists_lower_bound_ball_of_compact hls hnb hc u₀
  have htop := hconv.tauStar_eq_top_of_zero hnb hp hu₀ zero_lt_one hmStar
  have hpos : (0 : ℝ≥0∞) < tauStar φ p := by rw [htop]; exact ENNReal.zero_lt_top
  rw [tauStar] at hpos
  obtain ⟨τ, hτ1⟩ := lt_iSup_iff.1 hpos
  obtain ⟨hτpos, hτ2⟩ := lt_iSup_iff.1 hτ1
  obtain ⟨⟨u, hu⟩, _⟩ := lt_iSup_iff.1 hτ2
  exact ⟨τ, hτpos, u, hu⟩

/-- Sequential `σ`-lower semicontinuity of `|∂φ|` on `d`-bounded sublevels identifies the relaxed
slope `|∂⁻φ|` with `|∂φ|`. -/
theorem relaxedSlope_eq_metricSlope_of_seqLSC {σ : TopologicalSpace X} {φ : X → EReal}
    (hnb : NeverBot φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop) :
    relaxedSlope σ φ = metricSlope φ := by
  funext u
  refine le_antisymm (relaxedSlope_le_metricSlope σ φ (hnb u)) ?_
  exact le_iInf fun v => le_iInf fun hv => le_iInf fun hC => hslope_lsc hv hC

/-- For the metric topology `σ = inferInstance`, under Assumption 2.4.5 and `d`-lsc `φ`,
`|∂⁻φ| = |∂φ|` everywhere (by Corollary 2.4.10). -/
theorem relaxedSlope_self_eq_metricSlope_of_hasConvexMMFunctional {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) :
    relaxedSlope inferInstance φ = metricSlope φ := by
  have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  refine relaxedSlope_eq_metricSlope_of_seqLSC hnb fun v x hv _ => ?_
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((hv.eventually (hlsc_ms x c hc)).mono fun _ h => h.le)

/-! ### `AGS-2.4.11`: Corollary 2.4.11 (Existence of curves of maximal slope I, metric topology) -/

/-- **AGS Corollary 2.4.11 (`p = 2`, all `λ ∈ ℝ`):** under Assumption 2.4.5 and Assumptions 2.1a,c
for the metric topology, every `u₀ ∈ D(φ)` is the initial point of a `2`-GMM which is a `2`-curve
of maximal slope for `φ` with respect to `|∂φ|` on `(0, ∞)` and satisfies the energy identity. -/
theorem exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam)
    (hc : SeqCompactBoundedSublevels inferInstance φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM inferInstance φ 2 u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal 2) u (Icc 0 T)) ∧
      IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
          (metricSlope φ (u r)).toENNReal ^ (2 : ℝ).conjExponent /
            ENNReal.ofReal (2 : ℝ).conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv => by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hco := isCoercive_of_hasConvexMMFunctional_two hconv hls hnb hc hu₀
  have hrel := relaxedSlope_self_eq_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope inferInstance φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨u, hu0, hgmm, hac, hcurve, hid⟩ :=
    exists_isCurveOfMaximalSlope isCompatibleTopology_self (by norm_num : (1 : ℝ) < 2)
      hls hco hc hu₀ hg
  rw [hrel] at hcurve hid
  exact ⟨u, hu0, hgmm, hac, hcurve, hid⟩

/-- **AGS Corollary 2.4.11 (general `1 < p`, `λ = 0`):** under Assumption 2.4.5 with `λ = 0` and
Assumptions 2.1a,c for the metric topology, every `u₀ ∈ D(φ)` is the initial point of a `p`-GMM
which is a `p`-curve of maximal slope for `φ` with respect to `|∂φ|` on `(0, ∞)` and satisfies the
energy identity. -/
theorem exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric_p {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hc : SeqCompactBoundedSublevels inferInstance φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM inferInstance φ p u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (metricSlope φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv => by
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    exact Filter.le_liminf_of_le (by isBoundedDefault)
      ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hco := isCoercive_of_hasConvexMMFunctional_zero hconv hp hls hnb hc hu₀
  have hrel := relaxedSlope_self_eq_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope inferInstance φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨u, hu0, hgmm, hac, hcurve, hid⟩ :=
    exists_isCurveOfMaximalSlope isCompatibleTopology_self hp hls hco hc hu₀ hg
  rw [hrel] at hcurve hid
  exact ⟨u, hu0, hgmm, hac, hcurve, hid⟩

/-! ### `AGS-2.4.12`: Corollary 2.4.12 (Existence of curves of maximal slope II, general `σ`) -/

/-- **AGS Corollary 2.4.12 (`p = 2`, all `λ ∈ ℝ`):** under Assumption 2.4.5, Assumptions 2.1a,c
for a compatible topology `σ`, and sequential `σ`-lower semicontinuity of `|∂φ|` on `d`-bounded
sublevels, every `u₀ ∈ D(φ)` is the initial point of a `2`-GMM which is a `2`-curve of maximal
slope for `φ` with respect to `|∂φ|` on `(0, ∞)` and satisfies the energy identity. -/
theorem exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) (hls : SeqLSCOnBounded σ φ)
    (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM σ φ 2 u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal 2) u (Icc 0 T)) ∧
      IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
          (metricSlope φ (u r)).toENNReal ^ (2 : ℝ).conjExponent /
            ENNReal.ofReal (2 : ℝ).conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_two hconv hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨u, hu0, hgmm, hac, hcurve, hid⟩ :=
    exists_isCurveOfMaximalSlope hσ (by norm_num : (1 : ℝ) < 2) hls hco hc hu₀ hg
  rw [hrel] at hcurve hid
  exact ⟨u, hu0, hgmm, hac, hcurve, hid⟩

/-- **AGS Corollary 2.4.12 (general `1 < p`, `λ = 0`):** under Assumption 2.4.5 with `λ = 0`,
Assumptions 2.1a,c for a compatible topology `σ`, and sequential `σ`-lower semicontinuity of `|∂φ|`
on `d`-bounded sublevels, every `u₀ ∈ D(φ)` is the initial point of a `p`-GMM which is a `p`-curve
of maximal slope for `φ` with respect to `|∂φ|` on `(0, ∞)` and satisfies the energy identity. -/
theorem exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma_p {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) :
    ∃ u : ℝ → X, u 0 = u₀ ∧ IsGMM σ φ p u₀ u ∧
      (∀ T, IsACp (ENNReal.ofReal p) u (Icc 0 T)) ∧
      IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) ∧
      ∀ t, 0 < t → u t ∈ dom φ ∧
        φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
          (metricSlope φ (u r)).toENNReal ^ p.conjExponent /
            ENNReal.ofReal p.conjExponent) : ℝ≥0∞) : EReal) = φ u₀ := by
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_zero hconv hp hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨u, hu0, hgmm, hac, hcurve, hid⟩ :=
    exists_isCurveOfMaximalSlope hσ hp hls hco hc hu₀ hg
  rw [hrel] at hcurve hid
  exact ⟨u, hu0, hgmm, hac, hcurve, hid⟩

/-- **AGS Corollaries 2.4.11–2.4.12, Theorem 2.3.3 conclusions `(2.3.6)–(2.3.8)` (`p = 2`, all
`λ ∈ ℝ`, general `σ`):** along every sequence of discrete solutions realising `u ∈ GMM(Φ; u₀)` with
`u 0 = u₀`, the energies converge pointwise at every `t ≥ 0`, the discrete speeds converge to `|u'|`
in `L²(0, T)`, and the discrete slopes converge to `|∂φ|(u)` in `L²(0, T)`. -/
theorem tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) (hls : SeqLSCOnBounded σ φ)
    (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ 2 (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv_u : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t)))
    (hu0 : u 0 = u₀) :
    (∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t)))) ∧
      (∀ T, 0 < T →
        Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ (2 : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
          (metricSlope φ (u t)).toReal| ^ (2 : ℝ).conjExponent) atTop (𝓝 0)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_two hconv hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  refine ⟨tendsto_energy_of_seq hσ (by norm_num : (1 : ℝ) < 2) hls hco hc hu₀ hmesh hU hen hC
      hconv_u hu0 hg, fun T hT => ?_⟩
  have hst := tendsto_integral_speed_and_slope_of_seq hσ (by norm_num : (1 : ℝ) < 2) hls hco hc hu₀
    hmesh hU hen hC hconv_u hu0 hg hT
  simpa only [hrel] using hst

/-- **AGS Corollaries 2.4.11–2.4.12, Theorem 2.3.3 conclusions `(2.3.6)–(2.3.8)` (general `1 < p`,
`λ = 0`, general `σ`):** along every sequence realising `u ∈ GMM(Φ; u₀)` with `u 0 = u₀`, the
energies converge pointwise, the discrete speeds converge in `L^p(0, T)`, and the discrete slopes
converge to `|∂φ|(u)` in `L^q(0, T)`. -/
theorem tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma_p {σ : TopologicalSpace X}
    (hσ : IsCompatibleTopology σ) {φ : X → EReal} (hnb : NeverBot φ)
    (hconv : HasConvexMMFunctional φ 0) {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv_u : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (@nhds X σ (u t)))
    (hu0 : u 0 = u₀) :
    (∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t)))) ∧
      (∀ T, 0 < T →
        Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ p)
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
          (metricSlope φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0)) := by
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_zero hconv hp hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  refine ⟨tendsto_energy_of_seq hσ hp hls hco hc hu₀ hmesh hU hen hC hconv_u hu0 hg, fun T hT => ?_⟩
  have hst := tendsto_integral_speed_and_slope_of_seq hσ hp hls hco hc hu₀ hmesh hU hen hC hconv_u
    hu0 hg hT
  simpa only [hrel] using hst

/-- Metric-topology (`σ = d`) specialisation of
`tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma` (`p = 2`, all `λ ∈ ℝ`). -/
theorem tendsto_energy_speed_slope_of_hasConvexMMFunctional_metric {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) {lam : ℝ}
    (hconv : HasConvexMMFunctional φ lam) (hc : SeqCompactBoundedSublevels inferInstance φ)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ 2 (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv_u : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (𝓝 (u t)))
    (hu0 : u 0 = u₀) :
    (∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t)))) ∧
      (∀ T, 0 < T →
        Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ (2 : ℝ))
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
          (metricSlope φ (u t)).toReal| ^ (2 : ℝ).conjExponent) atTop (𝓝 0)) := by
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hms_lsc := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  refine tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma isCompatibleTopology_self hnb
    hconv hls hc (fun v x hv _ => le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hms_lsc x c hc)).mono fun _ h => h.le))
    hu₀ hmesh hU hen hC hconv_u hu0

/-- Metric-topology (`σ = d`) specialisation of
`tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma_p` (general `1 < p`, `λ = 0`). -/
theorem tendsto_energy_speed_slope_of_hasConvexMMFunctional_metric_p {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hc : SeqCompactBoundedSublevels inferInstance φ)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} {P : ℕ → Partition} {U : ℕ → ℕ → X}
    (hmesh : Tendsto (fun k => (P k).mesh) atTop (𝓝 0))
    (hU : ∀ k, IsDiscreteSolution φ p (P k) (U k))
    (hen : Tendsto (fun k => φ (U k 0)) atTop (𝓝 (φ u₀))) (hC : ∃ C : ℝ, ∀ k, dist (U k 0) u₀ ≤ C)
    (hconv_u : ∀ t, 0 ≤ t → Tendsto (fun k => (P k).interp (U k) t) atTop (𝓝 (u t)))
    (hu0 : u 0 = u₀) :
    (∀ t, 0 ≤ t → Tendsto (fun k => φ ((P k).interp (U k) t)) atTop (𝓝 (φ (u t)))) ∧
      (∀ T, 0 < T →
        Tendsto (fun k => ∫ t in Ioc 0 T, |(P k).speed (U k) t - (metricDeriv u t).toReal| ^ p)
          atTop (𝓝 0) ∧
        Tendsto (fun k => ∫ t in Ioc 0 T, |(metricSlope φ ((P k).interp (U k) t)).toReal -
          (metricSlope φ (u t)).toReal| ^ p.conjExponent) atTop (𝓝 0)) := by
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hms_lsc := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  refine tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma_p isCompatibleTopology_self hnb
    hconv hp hls hc (fun v x hv _ => le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault)
        ((hv.eventually (hms_lsc x c hc)).mono fun _ h => h.le))
    hu₀ hmesh hU hen hC hconv_u hu0

/-! ### Speed `limsup` estimate from the discrete and limit energy identities -/

/-- Elementary `ℝ≥0∞` cancellation for `limsup`: if eventually `x n + y n ≤ z n`, `z n → A + B`
(with `A, B < ⊤`), and `B ≤ liminf y`, then `limsup x ≤ A`. -/
private theorem limsup_le_of_add_le_tendsto {x y z : ℕ → ℝ≥0∞} {A B : ℝ≥0∞}
    (hA : A ≠ ⊤) (hB : B ≠ ⊤) (hadd : ∀ᶠ n in atTop, x n + y n ≤ z n)
    (hz : Tendsto z atTop (𝓝 (A + B))) (hy : B ≤ Filter.liminf y atTop) :
    Filter.limsup x atTop ≤ A := by
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  rcases eq_or_ne c ⊤ with rfl | hctop
  · exact le_top
  have hAc : A.toReal < c.toReal := (ENNReal.toReal_lt_toReal hA hctop).2 hc
  set δ : ℝ := (c.toReal - A.toReal) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hAB_pos : 0 < A.toReal + B.toReal + δ := by
    have hA0 : 0 ≤ A.toReal := ENNReal.toReal_nonneg
    have hB0 : 0 ≤ B.toReal := ENNReal.toReal_nonneg
    linarith
  have hz_lt : A + B < ENNReal.ofReal (A.toReal + B.toReal + δ) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hA, ← ENNReal.ofReal_toReal hB]
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_lt_ofReal_iff hAB_pos]
    linarith
  have hz_ev : ∀ᶠ n in atTop, z n < ENNReal.ofReal (A.toReal + B.toReal + δ) :=
    hz.eventually (gt_mem_nhds hz_lt)
  have hy_ev : ∀ᶠ n in atTop, ENNReal.ofReal (B.toReal - δ) ≤ y n := by
    rcases le_or_gt (B.toReal - δ) 0 with h0 | hpos
    · rw [ENNReal.ofReal_of_nonpos h0]; exact Eventually.of_forall fun _ => bot_le
    · have hlt : ENNReal.ofReal (B.toReal - δ) < B := by
        conv_rhs => rw [← ENNReal.ofReal_toReal hB]
        rw [ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        linarith
      exact (Filter.eventually_lt_of_lt_liminf (hlt.trans_le hy)).mono fun _ h => h.le
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [hadd, hz_ev, hy_ev] with n h1 h2 h3
  have hxn_lt_top : x n < ⊤ :=
    lt_of_le_of_lt (le_self_add.trans h1) (h2.trans ENNReal.ofReal_lt_top)
  have hsum : x n + ENNReal.ofReal (B.toReal - δ) ≤ ENNReal.ofReal (A.toReal + B.toReal + δ) :=
    (add_le_add le_rfl h3).trans (h1.trans h2.le)
  have hsum_R := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum
  rw [ENNReal.toReal_add hxn_lt_top.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hAB_pos.le] at hsum_R
  have hle_max : B.toReal - δ ≤ (ENNReal.ofReal (B.toReal - δ)).toReal := by
    rcases le_or_gt (B.toReal - δ) 0 with h0 | hpos
    · exact h0.trans ENNReal.toReal_nonneg
    · rw [ENNReal.toReal_ofReal hpos.le]
  have hδ3 : 2 * δ < c.toReal - A.toReal := by dsimp only [δ]; linarith
  have hx_R : (x n).toReal ≤ c.toReal := by linarith
  rw [← ENNReal.ofReal_toReal hxn_lt_top.ne, ← ENNReal.ofReal_toReal hctop]
  exact ENNReal.ofReal_le_ofReal hx_R

/-- **Speed `L^p` norm `limsup` estimate (AGS (2.3.7)–(2.3.8) norm bound) for every real `1 < p`:**
along the Corollary 3.3.4 subsequence, when `|∂⁻φ|` is a strong upper gradient,
`limsup_n ∫_0^T |U_n'|^p ≤ ∫_0^T |∂⁻φ|(u)^q` for every `T > 0`. -/
theorem DiscreteSolutionLimit.limsup_lintegral_speed_rpow_le {σ : TopologicalSpace X}
    {φ : X → EReal} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] {P : ℕ → Partition} {U : ℕ → ℕ → X}
    {V : ℕ → ℝ → X} {u₀ : X} {u : ℝ → X} {e A : ℝ → ℝ}
    (hL : DiscreteSolutionLimit σ φ p P U V u₀ u e A)
    {τs : ℝ} {us : X} {m : ℝ} (h : DeGiorgiSetting φ p τs us m)
    (hmesh : Tendsto (fun n => (P n).mesh) atTop (𝓝 0))
    (hU : ∀ n, IsDiscreteSolution φ p (P n) (U n)) (h0 : ∀ n, U n 0 ∈ dom φ)
    (hu₀ : u₀ ∈ dom φ) (hg : IsStrongUpperGradient φ fun x => (relaxedSlope σ φ x).toENNReal)
    {T : ℝ} (hT : 0 < T) :
    Filter.limsup (fun n => ∫⁻ r in Ioc 0 T, ENNReal.ofReal ((P n).speed (U n) r ^ p)) atTop ≤
      ∫⁻ r in Ioc 0 T, (relaxedSlope σ φ (u r)).toENNReal ^ p.conjExponent := by
  have hp := h.one_lt
  have hp0 := h.p_pos
  set q : ℝ := p.conjExponent
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  set kp : ℝ≥0∞ := ENNReal.ofReal p
  set kq : ℝ≥0∞ := ENNReal.ofReal q
  have kp0 : kp ≠ 0 := (ENNReal.ofReal_pos.2 hp0).ne'
  have kq0 : kq ≠ 0 := (ENNReal.ofReal_pos.2 hq0).ne'
  have hD : (dom φ).Nonempty := ⟨u₀, hu₀⟩
  obtain ⟨hcurve, hid⟩ := hL.isCurveOfMaximalSlope h hmesh hU h0 hu₀ hg
  obtain ⟨hdomT, hET, heT⟩ := hid T hT
  -- `|u'|^p = |∂⁻φ|(u)^q` a.e. on `(0, T]`, so `∫ (|u'|^p/p + |∂⁻φ|(u)^q/q) = L = L/kp + L/kq`
  have hae_eq : (fun r => metricDeriv u r ^ p) =ᵐ[volume.restrict (Ioc 0 T)]
      (fun r => (relaxedSlope σ φ (u r)).toENNReal ^ q) := by
    obtain ⟨_, _, _, hae⟩ := hcurve.ae_eq isOpen_Ioi ordConnected_Ioi hp (hg.isWeakUpperGradient h.nb)
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae] with r hr hrIoc
    exact (hr hrIoc.1).1
  have hkpq_inv : kp⁻¹ + kq⁻¹ = 1 := by
    dsimp only [kp, kq]
    rw [← ENNReal.ofReal_inv_of_pos hp0, ← ENNReal.ofReal_inv_of_pos hq0,
      ← ENNReal.ofReal_add (inv_nonneg.2 hp0.le) (inv_nonneg.2 hq0.le),
      hpq.inv_add_inv_eq_one, ENNReal.ofReal_one]
  set L : ℝ≥0∞ := ∫⁻ r in Ioc 0 T, (relaxedSlope σ φ (u r)).toENNReal ^ q
  have hsum_L : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / kp +
      (relaxedSlope σ φ (u r)).toENNReal ^ q / kq) = L := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_eq] with r hr
    rw [hr, div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hkpq_inv, mul_one]
  have hL_eq : L = ENNReal.ofReal (e 0 - e T) := by
    rw [← hsum_L]
    have h1 := hET
    have hL_fin : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / kp +
        (relaxedSlope σ φ (u r)).toENNReal ^ q / kq) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, EReal.coe_ennreal_top, ← EReal.coe_toReal hdomT.ne (h.nb _), EReal.coe_add_top] at h1
      exact (mem_dom.1 hu₀).ne h1.symm
    rw [heT, ← hL.energy_initial, ← EReal.coe_ennreal_toReal hL_fin.ne, ← EReal.coe_add,
      EReal.coe_eq_coe_iff] at h1
    rw [← ENNReal.ofReal_toReal hL_fin.ne]
    congr 1; linarith
  have hL_ne_top : L ≠ ⊤ := hL_eq ▸ ENNReal.ofReal_ne_top
  have hL_split : L / kp + L / kq = L := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_add, hkpq_inv, mul_one]
  -- Discrete energy bound on `(0, T]` for large `n`
  set a : ℕ → ℝ≥0∞ := fun n => ∫⁻ r in Ioc 0 T, ENNReal.ofReal ((P n).speed (U n) r ^ p)
  set b : ℕ → ℝ≥0∞ := fun n => ∫⁻ r in Ioc 0 T, ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)
  set z : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal ((φ ((P n).interp (U n) 0)).toReal -
    (φ ((P n).interp (U n) T)).toReal)
  have hdiv : ∀ (f : ℝ → ℝ≥0∞) (k : ℝ≥0∞), k ≠ 0 →
      ∫⁻ r in Ioc 0 T, f r / k = (∫⁻ r in Ioc 0 T, f r) / k := fun f k hk => by
    simp_rw [div_eq_mul_inv]; exact lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 hk)
  have hadd_ev : ∀ᶠ n in atTop, a n / kp + b n / kq ≤ z n := by
    filter_upwards [hmesh.eventually_lt_const h.pos] with n hmn
    have hdisc := discrete_energy_lintegral_le h hmn (hU n) (h0 n) (s := 0) (s' := 0) (t := T)
      (by simp [(P n).index_eq_zero_iff.2 le_rfl]) hT.le
    have hspm : Measurable (fun r => ENNReal.ofReal ((P n).speed (U n) r ^ p) / kp) :=
      (ENNReal.measurable_ofReal.comp (((P n).measurable_speed _).pow_const p)).div_const _
    rw [lintegral_add_left hspm, hdiv _ _ kp0, hdiv _ _ kq0] at hdisc
    exact hdisc
  have hz_lim : Tendsto z atTop (𝓝 (L / kp + L / kq)) := by
    rw [hL_split, hL_eq]
    have c0 := (EReal.tendsto_toReal (EReal.coe_ne_top (e 0)) (EReal.coe_ne_bot _)).comp
      (hL.energy_tendsto 0 le_rfl)
    have cT := (EReal.tendsto_toReal (EReal.coe_ne_top (e T)) (EReal.coe_ne_bot _)).comp
      (hL.energy_tendsto T hT.le)
    simp only [EReal.toReal_coe] at c0 cT
    exact (ENNReal.continuous_ofReal.tendsto _).comp (c0.sub cT)
  -- Fatou on `b n`: `L / kq ≤ liminf (b n / kq)`
  have hb_liminf : L / kq ≤ Filter.liminf (fun n => b n / kq) atTop := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hmesh.eventually_lt_const h.pos)
    have hGm : ∀ n, Measurable fun r =>
        ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p) := fun n =>
      ENNReal.measurable_ofReal.comp ((measurable_deGiorgiG h.nb hD hp h.bot_lt h.nonempty
        (fun k => ((P (n + N)).step_le_mesh k).trans_lt (hN (n + N) (by omega)))
        (U (n + N))).pow_const p)
    have hFatou : L ≤ Filter.liminf b atTop := by
      calc L ≤ ∫⁻ r in Ioc 0 T, limGp φ p P U r :=
            setLIntegral_mono' measurableSet_Ioc fun r hr => hL.relaxedSlope_rpow_le_limGp hp hr.1
        _ = ∫⁻ r in Ioc 0 T, Filter.liminf
              (fun n => ENNReal.ofReal (deGiorgiG φ p (P (n + N)) (U (n + N)) r ^ p)) atTop :=
            setLIntegral_congr_fun measurableSet_Ioc fun r _ =>
              (liminf_nat_add (fun n => ENNReal.ofReal (deGiorgiG φ p (P n) (U n) r ^ p)) N).symm
        _ ≤ Filter.liminf (fun n => b (n + N)) atTop := lintegral_liminf_le hGm
        _ = Filter.liminf b atTop := liminf_nat_add b N
    exact (ENNReal.div_le_div_right hFatou kq).trans
      (liminf_div_le_liminf_div kq0 ENNReal.ofReal_ne_top)
  have hA_ne_top : L / kp ≠ ⊤ := ENNReal.div_ne_top hL_ne_top kp0
  have hB_ne_top : L / kq ≠ ⊤ := ENNReal.div_ne_top hL_ne_top kq0
  have hlim_div : Filter.limsup (fun n => a n / kp) atTop ≤ L / kp :=
    limsup_le_of_add_le_tendsto hA_ne_top hB_ne_top hadd_ev hz_lim hb_liminf
  -- Multiply by `kp`: `limsup a ≤ L`
  refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
  have hdiv_lt : L / kp < c / kp := by
    rw [ENNReal.div_lt_iff (Or.inl kp0) (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.div_mul_cancel kp0 ENNReal.ofReal_ne_top]
    exact hc
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [Filter.eventually_lt_of_limsup_lt (hlim_div.trans_lt hdiv_lt)] with n hn
  have hmul : a n / kp * kp ≤ c / kp * kp := by gcongr
  rwa [ENNReal.div_mul_cancel kp0 ENNReal.ofReal_ne_top,
    ENNReal.div_mul_cancel kp0 ENNReal.ofReal_ne_top] at hmul

/-! ### End-to-end `AGS-2.4.15` & Remarks 2.4.16–2.4.17 for generalized minimizing movements -/

/-- **AGS Theorem 2.4.15 & Remark 2.4.16 (end-to-end `IsGMM` form, `p = 2`, all `λ ∈ ℝ`):**
under Assumption 2.4.5, Assumptions 2.1a,c for a compatible topology `σ`, and sequential
`σ`-lower semicontinuity of `|∂φ|` on `d`-bounded sublevels, every `u ∈ GMM(Φ; u₀)` with
`u₀ ∈ D(φ)` and `u 0 = u₀` enjoys all regularising properties (i)–(iii) of Theorem 2.4.15 (with
the corrected convexity statement of Theorem 2.4.15(ii) subtracting `φ̄ ≤ inf φ ∘ u`), and extends
to `t = 0` when `u₀ ∈ D(|∂φ|)`. -/
theorem IsGMM.convex_regularity {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam)
    (hls : SeqLSCOnBounded σ φ) (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} (hgmm : IsGMM σ φ 2 u₀ u) (hu0 : u 0 = u₀) :
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => Real.exp (lam * t) * (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ∀ φBar : ℝ, φBar ≤ (φ u₀).toReal → (∀ t ∈ Ioc 0 T, φBar ≤ (φ (u t)).toReal) →
      ConvexOn ℝ (Icc 0 T) (fun t => Real.exp (2 * min lam 0 * t) * ((φ (u t)).toReal - φBar))) ∧
    (∀ T > 0, ENNReal.ofReal (T / 2 * (metricSlope φ (u T)).toReal ^ 2) ≤
      ENNReal.ofReal (Real.exp (2 * max (-lam) 0 * T)) * (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ 2 ≤
        (1 + 2 * max lam 0 * T) * Real.exp (-2 * lam * T) *
          ((φ u₀).toReal - (⨅ v : X, φ v).toReal)) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (metricSlope φ (u t)).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ 2)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
      Tendsto (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (𝓝[>] 0)
        (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (u s) u₀ / s) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ u₀).toReal ^ 2)) (Ici 0) 0) := by
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) := ⟨by norm_num⟩
  have hp2 : (1 : ℝ) < 2 := by norm_num
  have h2conj : (2 : ℝ).conjExponent = 2 := by rw [Real.conjExponent]; norm_num
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_two hconv hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨P, U, hmesh, hU, hen, hC, hconv_u⟩ := hgmm
  obtain ⟨k, V, e, A, τs, us, m, hk, hs, h0, hV, hL⟩ :=
    exists_discreteSolutionLimit_of_seq hσ hp2 hls hco hc hu₀ hmesh hU hen hC hconv_u hu0
  have hmesh_k : Tendsto (fun n => (P (k n)).mesh) atTop (𝓝 0) := hmesh.comp hk.tendsto_atTop
  obtain ⟨hcurve, hid⟩ := hL.isCurveOfMaximalSlope hs hmesh_k (fun n => hU (k n)) h0 hu₀ hg
  -- Right limit at `0`
  have hlim0 := hu0 ▸ ((hL.ac 1).one_of_Icc Fact.out).tendsto_nhdsGT_zero
  -- Pointwise slope lsc along the subsequence
  have hslope_pt : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤
      Filter.liminf (fun n => (metricSlope φ ((P (k n)).interp (U (k n)) t)).toENNReal) atTop := by
    intro t ht
    obtain ⟨R, hR⟩ := hL.bounded t ht.le
    have hE_bdd : ∃ E : ℝ, ∀ n, φ ((P (k n)).interp (U (k n)) t) ≤ E := by
      have hconvE := hL.energy_tendsto t ht.le
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hconvE.eventually (Iio_mem_nhds
        (EReal.coe_lt_coe_iff.2 (lt_add_one (e t)))))
      set M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
        (fun j => (φ ((P (k j)).interp (U (k j)) t)).toReal)
      refine ⟨max M0 (e t + 1), fun n => ?_⟩
      by_cases hn : n < N + 1
      · have hdom_n : (P (k n)).interp (U (k n)) t ∈ dom φ :=
          (hU (k n)).mem_dom hnb (h0 n) _
        rw [← EReal.coe_toReal hdom_n.ne (hnb _), EReal.coe_le_coe_iff]
        exact (Finset.le_sup' (f := fun j => (φ ((P (k j)).interp (U (k j)) t)).toReal)
          (Finset.mem_range.2 hn)).trans (le_max_left _ _)
      · exact (hN n (by omega)).le.trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))
    obtain ⟨E, hE⟩ := hE_bdd
    have hC_t : ∃ C : ℝ, ∀ n, dist ((P (k n)).interp (U (k n)) t) (u t) ≤ C ∧
        φ ((P (k n)).interp (U (k n)) t) ≤ C := by
      refine ⟨max (R + dist u₀ (u t)) E, fun n => ⟨?_, (hE n).trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))⟩⟩
      calc dist ((P (k n)).interp (U (k n)) t) (u t)
          ≤ dist ((P (k n)).interp (U (k n)) t) u₀ + dist u₀ (u t) := dist_triangle _ _ _
        _ ≤ R + dist u₀ (u t) := add_le_add (hR n t ⟨ht.le, le_rfl⟩).1 le_rfl
        _ ≤ max (R + dist u₀ (u t)) E := le_max_left _ _
    have hl := hslope_lsc (hL.step_tendsto t ht.le) hC_t
    -- Direct `EReal → ℝ≥0∞` transfer
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
    have hlt_E : ((c.toReal : ℝ) : EReal) < metricSlope φ (u t) := by
      rcases eq_or_ne (metricSlope φ (u t)) ⊤ with htop | hntop
      · rw [htop]; exact EReal.coe_lt_top _
      · rw [EReal.toENNReal_of_ne_top hntop, ← ENNReal.ofReal_toReal hc_ne] at hc
        have hpos : 0 < (metricSlope φ (u t)).toReal := by
          by_contra hle; push Not at hle; rw [ENNReal.ofReal_of_nonpos hle] at hc; exact not_lt_bot hc
        rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hc
        have hnb_ms : metricSlope φ (u t) ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))
        rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]; exact hc
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt_E.trans_le hl)] with n hn
    have h1 := EReal.toENNReal_le_toENNReal hn.le
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_toReal hc_ne] at h1
  -- Measurability & finiteness & limsup bound on `(0, T]`
  have hcurve' : IsCurveOfMaximalSlope 2 φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) := by
    rwa [hrel] at hcurve
  have hid' : ∀ t, 0 < t → u t ∈ dom φ ∧
      φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) : ℝ≥0∞) : EReal) = φ u₀ := by
    intro t ht
    have h1 := hid t ht
    rw [hrel, h2conj] at h1
    exact ⟨h1.1, h1.2.1⟩
  have hmeas_ms : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal) (volume.restrict (Ioi 0)) := by
    have hstrong := isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal)
        (volume.restrict (Ioo (0 : ℝ) (n + 1 : ℝ))) := fun n => by
      have hAC : IsACp 1 u (Ioo 0 (n + 1 : ℝ)) :=
        ((hL.ac (n + 1 : ℝ)).one_of_Icc Fact.out).mono Ioo_subset_Icc_self
      exact aemeasurable_of_measurable_restrict measurableSet_Ioo
        (hstrong isOpen_Ioo ordConnected_Ioo hAC).1
    have hUn : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) := by
      ext r; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun hr => let ⟨n, hn⟩ := exists_nat_gt r; ⟨n, hr, by linarith⟩, fun ⟨_, hr, _⟩ => hr⟩
    rw [hUn]
    exact aemeasurable_iUnion_iff.2 hmeas_n
  have hfin_ms : ∀ T > 0, ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) < ⊤ := by
    intro T hT
    have h1 := (hid' T hT).2
    have hInt : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ (2 : ℝ) / ENNReal.ofReal 2 +
        (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, EReal.coe_ennreal_top, ← EReal.coe_toReal (hid' T hT).1.ne (hnb _),
        EReal.coe_add_top] at h1
      exact (mem_dom.1 hu₀).ne h1.symm
    have hdiv : ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2 < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun _ => le_add_self) hInt
    have hmul : ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) =
        (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) / ENNReal.ofReal 2) *
          ENNReal.ofReal 2 := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun r => (ENNReal.div_mul_cancel (by norm_num) ENNReal.ofReal_ne_top).symm
    rw [hmul]
    exact ENNReal.mul_lt_top hdiv ENNReal.ofReal_lt_top
  have hlimsup_ms : ∀ T > 0,
      Filter.limsup (fun n => ∫⁻ r in Ioc 0 T, (metricSlope φ ((P (k n)).interp (U (k n)) r)).toENNReal ^ (2 : ℝ)) atTop ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ (2 : ℝ) := by
    intro T hT
    have hsp := hL.limsup_lintegral_speed_rpow_le hs hmesh_k (fun n => hU (k n)) h0 hu₀ hg hT
    rw [hrel, h2conj] at hsp
    refine (Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)).trans hsp
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h1 := metricSlope_interp_rpow_le_speed_rpow hnb hp2 (hU (k n)) (h0 n) hr.1
    rw [h2conj, ENNReal.ofReal_rpow_of_nonneg ((P (k n)).speed_nonneg _ r) (by norm_num)] at h1
    exact h1
  have hmono := exists_antitone_ae_eq_of_discrete_approx hnb hconv hmesh_k (fun n => hU (k n)) h0
    hslope_pt hmeas_ms hfin_ms hlimsup_ms
  have hres := convex_regularity_of_monotone_slope hlsc hnb hconv hu₀ hlim0 hcurve' hid' hmono
  have huExt_eq_u : ∀ t, (if t = 0 then u₀ else u t) = u t := fun t => by
    split_ifs with h <;> [exact h ▸ hu0.symm; rfl]
  simpa only [huExt_eq_u] using hres

/-- **AGS Theorem 2.4.15 & Remark 2.4.16 (metric topology, `p = 2`, all `λ ∈ ℝ`).** -/
theorem IsGMM.convex_regularity_metric {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) {lam : ℝ} (hconv : HasConvexMMFunctional φ lam)
    (hc : SeqCompactBoundedSublevels inferInstance φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    {u : ℝ → X} (hgmm : IsGMM inferInstance φ 2 u₀ u) (hu0 : u 0 = u₀) :
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => Real.exp (lam * t) * (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ∀ φBar : ℝ, φBar ≤ (φ u₀).toReal → (∀ t ∈ Ioc 0 T, φBar ≤ (φ (u t)).toReal) →
      ConvexOn ℝ (Icc 0 T) (fun t => Real.exp (2 * min lam 0 * t) * ((φ (u t)).toReal - φBar))) ∧
    (∀ T > 0, ENNReal.ofReal (T / 2 * (metricSlope φ (u T)).toReal ^ 2) ≤
      ENNReal.ofReal (Real.exp (2 * max (-lam) 0 * T)) * (φ u₀ - moreauYosidaP φ 2 T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ 2 ≤
        (1 + 2 * max lam 0 * T) * Real.exp (-2 * lam * T) *
          ((φ u₀).toReal - (⨅ v : X, φ v).toReal)) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t) (𝓝 (metricSlope φ (u t)).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ 2)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, Real.exp (lam * t) * (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
      Tendsto (fun s => Real.exp (lam * s) * (metricSlope φ (u s)).toReal) (𝓝[>] 0)
        (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (u s) u₀ / s) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ u₀).toReal ^ 2)) (Ici 0) 0) := by
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault) ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  have hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (𝓝 x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop := fun v x hv _ =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault) ((hv.eventually (hlsc_ms x c hc)).mono fun _ h => h.le)
  exact hgmm.convex_regularity isCompatibleTopology_self hnb hconv hls hc hslope_lsc hu₀ hu0

/-- **AGS Theorem 2.4.15 & Remarks 2.4.16–2.4.17 (end-to-end `IsGMM` form, general `1 < p`, `λ = 0`):**
under Assumption 2.4.5 with `λ = 0`, Assumptions 2.1a,c for a compatible topology `σ`, and
sequential `σ`-lower semicontinuity of `|∂φ|` on `d`-bounded sublevels, every `u ∈ GMM(Φ; u₀)`
with `u₀ ∈ D(φ)` and `u 0 = u₀` satisfies all `p`-regularising properties (2.4.27)–(2.4.28),
and extends to `t = 0` when `u₀ ∈ D(|∂φ|)`. -/
theorem IsGMM.convex_regularity_p {σ : TopologicalSpace X} (hσ : IsCompatibleTopology σ)
    {φ : X → EReal} (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hls : SeqLSCOnBounded σ φ) (hc : SeqCompactBoundedSublevels σ φ)
    (hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (@nhds X σ x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop)
    {u₀ : X} (hu₀ : u₀ ∈ dom φ) {u : ℝ → X} (hgmm : IsGMM σ φ p u₀ u) (hu0 : u 0 = u₀) :
    let q : ℝ := p.conjExponent
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ConvexOn ℝ (Icc 0 T) (fun t => (φ (u t)).toReal)) ∧
    (∀ T > 0, ENNReal.ofReal (T / q * (metricSlope φ (u T)).toReal ^ q) ≤
      (φ u₀ - moreauYosidaP φ p T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ q ≤ (φ u₀).toReal - (⨅ v : X, φ v).toReal) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t)
        (𝓝 ((metricSlope φ (u t)).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ q)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
      Tendsto (fun s => (metricSlope φ (u s)).toReal) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (u s) u₀ / s) (𝓝[>] 0)
        (𝓝 ((metricSlope φ u₀).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ u₀).toReal ^ q)) (Ici 0) 0) := by
  intro q
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hq0 : 0 < q := hpq.symm.pos
  have hlsc := hls.metric_lowerSemicontinuous hσ
  have hco := isCoercive_of_hasConvexMMFunctional_zero hconv hp hls hnb hc hu₀
  have hrel := relaxedSlope_eq_metricSlope_of_seqLSC hnb hslope_lsc
  have hg : IsStrongUpperGradient φ (fun x => (relaxedSlope σ φ x).toENNReal) := by
    rw [hrel]
    exact isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  obtain ⟨P, U, hmesh, hU, hen, hC, hconv_u⟩ := hgmm
  obtain ⟨k, V, e, A, τs, us, m, hk, hs, h0, hV, hL⟩ :=
    exists_discreteSolutionLimit_of_seq hσ hp hls hco hc hu₀ hmesh hU hen hC hconv_u hu0
  have hmesh_k : Tendsto (fun n => (P (k n)).mesh) atTop (𝓝 0) := hmesh.comp hk.tendsto_atTop
  obtain ⟨hcurve, hid⟩ := hL.isCurveOfMaximalSlope hs hmesh_k (fun n => hU (k n)) h0 hu₀ hg
  have hlim0 := hu0 ▸ ((hL.ac 1).one_of_Icc Fact.out).tendsto_nhdsGT_zero
  have hslope_pt : ∀ t > 0, (metricSlope φ (u t)).toENNReal ≤
      Filter.liminf (fun n => (metricSlope φ ((P (k n)).interp (U (k n)) t)).toENNReal) atTop := by
    intro t ht
    obtain ⟨R, hR⟩ := hL.bounded t ht.le
    have hE_bdd : ∃ E : ℝ, ∀ n, φ ((P (k n)).interp (U (k n)) t) ≤ E := by
      have hconvE := hL.energy_tendsto t ht.le
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hconvE.eventually (Iio_mem_nhds
        (EReal.coe_lt_coe_iff.2 (lt_add_one (e t)))))
      set M0 : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.2 (Nat.succ_pos N)⟩
        (fun j => (φ ((P (k j)).interp (U (k j)) t)).toReal)
      refine ⟨max M0 (e t + 1), fun n => ?_⟩
      by_cases hn : n < N + 1
      · have hdom_n : (P (k n)).interp (U (k n)) t ∈ dom φ :=
          (hU (k n)).mem_dom hnb (h0 n) _
        rw [← EReal.coe_toReal hdom_n.ne (hnb _), EReal.coe_le_coe_iff]
        exact (Finset.le_sup' (f := fun j => (φ ((P (k j)).interp (U (k j)) t)).toReal)
          (Finset.mem_range.2 hn)).trans (le_max_left _ _)
      · exact (hN n (by omega)).le.trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))
    obtain ⟨E, hE⟩ := hE_bdd
    have hC_t : ∃ C : ℝ, ∀ n, dist ((P (k n)).interp (U (k n)) t) (u t) ≤ C ∧
        φ ((P (k n)).interp (U (k n)) t) ≤ C := by
      refine ⟨max (R + dist u₀ (u t)) E, fun n => ⟨?_, (hE n).trans (EReal.coe_le_coe_iff.2 (le_max_right _ _))⟩⟩
      calc dist ((P (k n)).interp (U (k n)) t) (u t)
          ≤ dist ((P (k n)).interp (U (k n)) t) u₀ + dist u₀ (u t) := dist_triangle _ _ _
        _ ≤ R + dist u₀ (u t) := add_le_add (hR n t ⟨ht.le, le_rfl⟩).1 le_rfl
        _ ≤ max (R + dist u₀ (u t)) E := le_max_left _ _
    have hl := hslope_lsc (hL.step_tendsto t ht.le) hC_t
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt (hc.trans_le le_top)
    have hlt_E : ((c.toReal : ℝ) : EReal) < metricSlope φ (u t) := by
      rcases eq_or_ne (metricSlope φ (u t)) ⊤ with htop | hntop
      · rw [htop]; exact EReal.coe_lt_top _
      · rw [EReal.toENNReal_of_ne_top hntop, ← ENNReal.ofReal_toReal hc_ne] at hc
        have hpos : 0 < (metricSlope φ (u t)).toReal := by
          by_contra hle; push Not at hle; rw [ENNReal.ofReal_of_nonpos hle] at hc; exact not_lt_bot hc
        rw [ENNReal.ofReal_lt_ofReal_iff hpos] at hc
        have hnb_ms : metricSlope φ (u t) ≠ ⊥ :=
          ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (metricSlope_nonneg φ _))
        rw [← EReal.coe_toReal hntop hnb_ms, EReal.coe_lt_coe_iff]; exact hc
    refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [Filter.eventually_lt_of_lt_liminf (hlt_E.trans_le hl)] with n hn
    have h1 := EReal.toENNReal_le_toENNReal hn.le
    rwa [EReal.toENNReal_of_ne_top (EReal.coe_ne_top _), EReal.toReal_coe,
      ENNReal.ofReal_toReal hc_ne] at h1
  have hcurve' : IsCurveOfMaximalSlope p φ (fun x => (metricSlope φ x).toENNReal) u (Ioi 0) := by
    rwa [hrel] at hcurve
  have hid' : ∀ t, 0 < t → u t ∈ dom φ ∧
      φ (u t) + ((∫⁻ r in Ioc 0 t, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) : ℝ≥0∞) : EReal) = φ u₀ := by
    intro t ht
    have h1 := hid t ht
    rw [hrel] at h1
    exact ⟨h1.1, h1.2.1⟩
  have hmeas_ms : AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal) (volume.restrict (Ioi 0)) := by
    have hstrong := isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
    have hmeas_n : ∀ n : ℕ, AEMeasurable (fun r => (metricSlope φ (u r)).toENNReal)
        (volume.restrict (Ioo (0 : ℝ) (n + 1 : ℝ))) := fun n => by
      have hAC : IsACp 1 u (Ioo 0 (n + 1 : ℝ)) :=
        ((hL.ac (n + 1 : ℝ)).one_of_Icc Fact.out).mono Ioo_subset_Icc_self
      exact aemeasurable_of_measurable_restrict measurableSet_Ioo
        (hstrong isOpen_Ioo ordConnected_Ioo hAC).1
    have hUn : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1 : ℝ) := by
      ext r; simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      exact ⟨fun hr => let ⟨n, hn⟩ := exists_nat_gt r; ⟨n, hr, by linarith⟩, fun ⟨_, hr, _⟩ => hr⟩
    rw [hUn]
    exact aemeasurable_iUnion_iff.2 hmeas_n
  have hfin_ms : ∀ T > 0, ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q < ⊤ := by
    intro T hT
    have h1 := (hid' T hT).2
    have hInt : ∫⁻ r in Ioc 0 T, (metricDeriv u r ^ p / ENNReal.ofReal p +
        (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) < ⊤ := by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, EReal.coe_ennreal_top, ← EReal.coe_toReal (hid' T hT).1.ne (hnb _),
        EReal.coe_add_top] at h1
      exact (mem_dom.1 hu₀).ne h1.symm
    have hdiv : ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q < ⊤ :=
      lt_of_le_of_lt (lintegral_mono fun _ => le_add_self) hInt
    have hmul : ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q =
        (∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q / ENNReal.ofReal q) *
          ENNReal.ofReal q := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun r =>
        (ENNReal.div_mul_cancel (ENNReal.ofReal_pos.2 hq0).ne' ENNReal.ofReal_ne_top).symm
    rw [hmul]
    exact ENNReal.mul_lt_top hdiv ENNReal.ofReal_lt_top
  have hlimsup_ms : ∀ T > 0,
      Filter.limsup (fun n => ∫⁻ r in Ioc 0 T, (metricSlope φ ((P (k n)).interp (U (k n)) r)).toENNReal ^ q) atTop ≤
        ∫⁻ r in Ioc 0 T, (metricSlope φ (u r)).toENNReal ^ q := by
    intro T hT
    have hsp := hL.limsup_lintegral_speed_rpow_le hs hmesh_k (fun n => hU (k n)) h0 hu₀ hg hT
    rw [hrel] at hsp
    refine (Filter.limsup_le_limsup (Eventually.of_forall fun n => ?_)).trans hsp
    refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
    have h1 := metricSlope_interp_rpow_le_speed_rpow hnb hp (hU (k n)) (h0 n) hr.1
    rw [ENNReal.ofReal_rpow_of_nonneg ((P (k n)).speed_nonneg _ r) hpq.pos.le] at h1
    exact h1
  have hmono := exists_antitone_ae_eq_of_discrete_approx_p hnb hconv hp (fun n => hU (k n)) h0
    hslope_pt hmeas_ms hfin_ms hlimsup_ms
  have hres := convex_regularity_of_monotone_slope_p hlsc hnb hconv hp hu₀ hlim0 hcurve' hid' hmono
  have huExt_eq_u : ∀ t, (if t = 0 then u₀ else u t) = u t := fun t => by
    split_ifs with h <;> [exact h ▸ hu0.symm; rfl]
  simpa only [huExt_eq_u] using hres

/-- **AGS Theorem 2.4.15 & Remarks 2.4.16–2.4.17 (metric topology, general `1 < p`, `λ = 0`).** -/
theorem IsGMM.convex_regularity_metric_p {φ : X → EReal} (hlsc : LowerSemicontinuous φ)
    (hnb : NeverBot φ) (hconv : HasConvexMMFunctional φ 0)
    {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 < p)
    (hc : SeqCompactBoundedSublevels inferInstance φ) {u₀ : X} (hu₀ : u₀ ∈ dom φ)
    {u : ℝ → X} (hgmm : IsGMM inferInstance φ p u₀ u) (hu0 : u 0 = u₀) :
    let q : ℝ := p.conjExponent
    (∀ a b, 0 < a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K u (Icc a b)) ∧
    (∀ t > 0, metricSlope φ (u t) < ⊤) ∧
    AntitoneOn (fun t => (metricSlope φ (u t)).toReal) (Ioi 0) ∧
    (∀ t > 0, ContinuousWithinAt (fun s => (metricSlope φ (u s)).toReal) (Ioi t) t) ∧
    (∀ T > 0, ConvexOn ℝ (Icc 0 T) (fun t => (φ (u t)).toReal)) ∧
    (∀ T > 0, ENNReal.ofReal (T / q * (metricSlope φ (u T)).toReal ^ q) ≤
      (φ u₀ - moreauYosidaP φ p T u₀).toENNReal) ∧
    (∀ T > 0, ⊥ < (⨅ v : X, φ v) →
      T * (metricSlope φ (u T)).toReal ^ q ≤ (φ u₀).toReal - (⨅ v : X, φ v).toReal) ∧
    (∀ t > 0,
      Tendsto (fun s => dist (u s) (u t) / (s - t)) (𝓝[>] t)
        (𝓝 ((metricSlope φ (u t)).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ (u t)).toReal ^ q)) (Ici t) t) ∧
    (metricSlope φ u₀ < ⊤ →
      (∀ t > 0, (metricSlope φ (u t)).toReal ≤ (metricSlope φ u₀).toReal) ∧
      (∀ T > 0, ∃ K : ℝ≥0, LipschitzOnWith K u (Icc 0 T)) ∧
      Tendsto (fun s => (metricSlope φ (u s)).toReal) (𝓝[>] 0) (𝓝 (metricSlope φ u₀).toReal) ∧
      Tendsto (fun s => dist (u s) u₀ / s) (𝓝[>] 0)
        (𝓝 ((metricSlope φ u₀).toReal ^ (q - 1))) ∧
      HasDerivWithinAt (fun s => (φ (u s)).toReal) (-((metricSlope φ u₀).toReal ^ q)) (Ici 0) 0) := by
  have hls : SeqLSCOnBounded inferInstance φ := fun v x _ hv =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault) ((hv.eventually (hlsc x c hc)).mono fun _ h => h.le)
  have hlsc_ms := lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional hlsc hnb hconv
  have hslope_lsc : ∀ ⦃v : ℕ → X⦄ ⦃x : X⦄, Tendsto v atTop (𝓝 x) →
      (∃ C : ℝ, ∀ n, dist (v n) x ≤ C ∧ φ (v n) ≤ C) →
      metricSlope φ x ≤ Filter.liminf (fun n => metricSlope φ (v n)) atTop := fun v x hv _ =>
    le_of_forall_lt_imp_le_of_dense fun c hc =>
      Filter.le_liminf_of_le (by isBoundedDefault) ((hv.eventually (hlsc_ms x c hc)).mono fun _ h => h.le)
  exact hgmm.convex_regularity_p isCompatibleTopology_self hnb hconv hp hls hc hslope_lsc hu₀ hu0

end GradientFlows
