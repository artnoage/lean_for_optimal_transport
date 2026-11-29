module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Mixture
public import EVIPaper.Sec4.Kernel
public import EVIPaper.Sec4.Consequences

/-!
# Section 4.5 (continued): the Bernstein density as an energy density, its slopes, and the
constants on both spaces (`ex:kernel`, `ex:bernstein`)

Paper: `sec-examples.tex`, Proposition `ex:kernel` (convexity, `-1 ≤ K_d' < 0`) and
Theorem `ex:bernstein`.

* `convexOn_kernel`, `slope_bounds`, `continuousAt_kernel` — convexity of `K_d` on
  `[0,∞)` and `-1 ≤ K_d' < 0` (the statements of `DimensionKernel.lean` of an earlier development by codex,
  re-proved on the Sec4 definitions).
* `bernstein n β m` — the density `E(c) = -βc + ∫ b^d K_d(c/b^d) dm(b)`;
  `bernstein_eq`: `E(c) = -(β + I(c)) c` with `I(c) = ∫ b/(b + c^{1/d}) dm(b) ∈ [0, m(ℝ)]`.
* `isEnergyDensity_bernstein` — `E` is convex on `[0,∞)`, `E(0) = 0`, continuous at `0`
  (Sec2 `IsEnergyDensity`).
* `slopeZero_bernstein`, `slopeInf_bernstein` — `E'(0⁺) = -(β + m(ℝ))`, `E'_∞ = -β`
  (Sec2 slopes; dominated convergence).
* `ex_bernstein_consequences` — with the interface `IsInternalEnergy`: the constant
  `-2(β + m(ℝ))` on `HK` and `-2 m(ℝ)` on `SHK`.

Here `m` is a finite measure on `ℝ` with `m`-a.e. `b > 0`, and `β` is any real number.
The half-line derivative is proved in `BernsteinRegularity` and SHK sharpness in
`Inst/Sec4/ReactionEnergy` (codex).
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec3

/-! ### The kernel: continuity, derivative bounds, convexity -/

theorem root_zero {d : ℝ} (hd : 0 < d) : root d 0 = 0 :=
  Real.zero_rpow (one_div_pos.mpr hd).ne'

theorem continuousAt_root {d c : ℝ} (hd : 0 < d) : ContinuousAt (root d) c :=
  continuousAt_id.rpow_const (Or.inr (one_div_pos.mpr hd).le)

theorem kernel_zero (d : ℝ) : kernel d 0 = 0 := by simp [kernel]

theorem continuousAt_kernel {d c : ℝ} (hd : 0 < d) (hc : 0 ≤ c) : ContinuousAt (kernel d) c := by
  have h1 : 1 + root d c ≠ 0 := ne_of_gt (by linarith [root_nonneg (d := d) hc])
  show ContinuousAt (fun c : ℝ => -c / (1 + root d c)) c
  exact (continuousAt_id.neg).div ((continuousAt_root hd).const_add 1) h1

/-- `-1 ≤ K_d'(c) < 0` for `c > 0`, `d ≥ 1`. -/
theorem slope_bounds {d c : ℝ} (hd : 1 ≤ d) (hc : 0 < c) : -1 ≤ slope d c ∧ slope d c < 0 := by
  have hs := root_pos (d := d) hc
  have hd0 : 0 < d := by linarith
  have h1 : 1 / d ≤ 1 := by rw [div_le_one hd0]; exact hd
  have h3 : 0 ≤ 1 / d := by positivity
  have h2 : 0 ≤ (1 - 1 / d) * root d c := mul_nonneg (by linarith) hs.le
  have hden : 0 < (1 + root d c) ^ 2 := by positivity
  unfold slope
  constructor
  · rw [neg_div, neg_le_neg_iff, div_le_one hden]
    nlinarith [mul_nonneg h3 hs.le]
  · rw [neg_div, neg_lt_zero]
    exact div_pos (by linarith) hden

theorem curvature_nonneg {d c : ℝ} (hd : 1 ≤ d) (hc : 0 < c) : 0 ≤ curvature d c := by
  have hs := root_pos (d := d) hc
  have hd0 : 0 < d := by linarith
  have h1 : 1 / d ≤ 1 := by rw [div_le_one hd0]; exact hd
  have h3 : 0 ≤ 1 / d := by positivity
  have h2 : 0 ≤ (1 - 1 / d) * root d c := mul_nonneg (by linarith) hs.le
  unfold curvature
  exact div_nonneg (mul_nonneg hs.le (by linarith)) (by positivity)

/-- **`K_d` is convex on `[0,∞)`** (Proposition `ex:kernel`). -/
theorem convexOn_kernel {d : ℝ} (hd : 1 ≤ d) : ConvexOn ℝ (Ici 0) (kernel d) := by
  have hd0 : 0 < d := by linarith
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hmono : MonotoneOn (slope d) (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t ht => (hasDerivAt_slope d t hd0.ne' ht).continuousAt.continuousWithinAt)
      (fun t ht => (hasDerivAt_slope d t hd0.ne'
        (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht' : t ∈ Ioi (0 : ℝ) := interior_subset ht
    rw [(hasDerivAt_slope d t hd0.ne' ht').deriv]
    exact curvature_nonneg hd ht'
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun c hc => (continuousAt_kernel hd0 hc).continuousWithinAt) ?_ ?_
  · intro c hc
    rw [hint] at hc
    exact (hasDerivAt_kernel d c hd0.ne' hc).differentiableAt.differentiableWithinAt
  · rw [hint]
    exact hmono.congr (fun t ht => ((hasDerivAt_kernel d t hd0.ne' ht).deriv).symm)

/-! ### The Bernstein density -/

/-- `I(c) = ∫ b/(b + c^{1/d}) dm(b)`. -/
noncomputable def bernI (n : ℕ) (m : Measure ℝ) (c : ℝ) : ℝ :=
  ∫ b, b / (b + root n c) ∂m

/-- **The Bernstein density** `E(c) = -βc + ∫ b^d K_d(c/b^d) dm(b)` (`ex:eq-f`). -/
noncomputable def bernstein (n : ℕ) (β : ℝ) (m : Measure ℝ) (c : ℝ) : ℝ :=
  -β * c + mixture m (fun b : ℝ => dilation (b ^ n) (kernel n)) c

section Bernstein

variable {n : ℕ} {m : Measure ℝ} [IsFiniteMeasure m]

theorem measurable_bernIntegrand (n : ℕ) (c : ℝ) :
    Measurable (fun b : ℝ => b / (b + root (n : ℝ) c)) :=
  measurable_id.div (measurable_id.add_const _)

omit [IsFiniteMeasure m] in
theorem bernIntegrand_mem (hm : ∀ᵐ b ∂m, 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    ∀ᵐ b ∂m, 0 ≤ b / (b + root (n : ℝ) c) ∧ b / (b + root (n : ℝ) c) ≤ 1 := by
  filter_upwards [hm] with b hb
  have hs := root_nonneg (d := (n : ℝ)) hc
  have h1 : 0 < b + root (n : ℝ) c := by linarith
  exact ⟨div_nonneg hb.le h1.le, (div_le_one h1).2 (by linarith)⟩

theorem integrable_bernIntegrand (hm : ∀ᵐ b ∂m, 0 < b) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun b : ℝ => b / (b + root (n : ℝ) c)) m := by
  refine (integrable_const (1 : ℝ)).mono' (measurable_bernIntegrand n c).aestronglyMeasurable ?_
  filter_upwards [bernIntegrand_mem (n := n) hm hc] with b hb
  rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
  exact hb.2

omit [IsFiniteMeasure m] in
theorem bernI_nonneg (hm : ∀ᵐ b ∂m, 0 < b) {c : ℝ} (hc : 0 ≤ c) : 0 ≤ bernI n m c := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [bernIntegrand_mem (n := n) hm hc] with b hb
  exact hb.1

theorem bernI_le (hm : ∀ᵐ b ∂m, 0 < b) {c : ℝ} (hc : 0 ≤ c) : bernI n m c ≤ m.real univ := by
  have h := integral_mono_ae (integrable_bernIntegrand (n := n) hm hc)
    (integrable_const (1 : ℝ)) (by
      filter_upwards [bernIntegrand_mem (n := n) hm hc] with b hb
      exact hb.2)
  have e : ∫ _ : ℝ, (1 : ℝ) ∂m = m.real univ := by simp [integral_const]
  rw [e] at h
  exact h

omit [IsFiniteMeasure m] in
/-- `E(c) = -(β + I(c)) c` for `c ≥ 0`. -/
theorem bernstein_eq (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    bernstein n β m c = -(β + bernI n m c) * c := by
  have h : (fun b : ℝ => dilation (b ^ n) (kernel n) c)
      =ᵐ[m] fun b : ℝ => -(b / (b + root (n : ℝ) c)) * c := by
    filter_upwards [hm] with b hb
    rw [dilation_kernel hn hb hc]
    ring
  simp only [bernstein, mixture, bernI]
  rw [integral_congr_ae h, integral_mul_const, integral_neg]
  ring

/-- The LMS condition of `ex:bernstein`, for the density `bernstein`. -/
theorem lmsCondition_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    LMSCondition n (-2 * (β + m.real univ)) (bernstein n β m) :=
  ex_bernstein hn m hm β

/-- **The Bernstein density is an energy density**: convex on `[0,∞)`, `E(0) = 0`,
continuous at zero (Theorem `ex:bernstein`). -/
theorem isEnergyDensity_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    IsEnergyDensity (bernstein n β m) := by
  have hD1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn
  have hInt : ∀ c ≥ 0, Integrable (fun b : ℝ => dilation (b ^ n) (kernel n) c) m :=
    fun c hc => integrable_dilation_of_linear_bound (a := fun b : ℝ => b ^ n) hc
      (fun x hx => abs_kernel_le n hx) (hm.mono fun b hb => pow_pos hb n)
      (measurable_dilation_kernel n c).aestronglyMeasurable
  have hmix : ConvexOn ℝ (Ici 0) (mixture m (fun b : ℝ => dilation (b ^ n) (kernel n))) :=
    convexOn_mixture (hm.mono fun b hb => convexOn_dilation (pow_pos hb n) (convexOn_kernel hD1))
      hInt
  have hlin : ConvexOn ℝ (Ici (0 : ℝ)) (fun c : ℝ => -β * c) :=
    ⟨convex_Ici 0, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  have hm0 : 0 ≤ m.real univ := measureReal_nonneg
  refine ⟨hlin.add hmix, ?_, ?_⟩
  · rw [bernstein_eq hn hm β le_rfl, mul_zero]
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hK : 0 < |β| + m.real univ + 1 := by
      have := abs_nonneg β
      linarith
    refine ⟨ε / (|β| + m.real univ + 1), by positivity, fun x hx hdist => ?_⟩
    have hx0 : (0 : ℝ) ≤ x := hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hdist
    rw [bernstein_eq hn hm β hx0, bernstein_eq hn hm β le_rfl, mul_zero, Real.dist_eq,
      sub_zero, abs_mul, abs_neg, abs_of_nonneg hx0]
    have hI0 := bernI_nonneg (n := n) hm hx0
    have hI1 := bernI_le (n := n) hm hx0
    have h1 : |β + bernI n m x| ≤ |β| + m.real univ :=
      abs_le.2 ⟨by linarith [neg_abs_le β], by linarith [le_abs_self β]⟩
    have h2 := (lt_div_iff₀ hK).1 hdist
    have h3 := mul_le_mul_of_nonneg_right h1 hx0
    linarith

/-- `I(c) → m(ℝ)` as `c ↓ 0`. -/
theorem tendsto_bernI_zero (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) :
    Tendsto (bernI n m) (𝓝[>] 0) (𝓝 (m.real univ)) := by
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have key := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := 𝓝[>] (0 : ℝ))
    (F := fun c b => b / (b + root (n : ℝ) c)) (f := fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · have e : ∫ _ : ℝ, (1 : ℝ) ∂m = m.real univ := by simp [integral_const]
    rw [e] at key
    exact key
  · exact Eventually.of_forall fun c => (measurable_bernIntegrand n c).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    filter_upwards [bernIntegrand_mem (n := n) hm hc'.le] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  · filter_upwards [hm] with b hb
    have hc : ContinuousAt (fun c : ℝ => b / (b + root (n : ℝ) c)) 0 :=
      continuousAt_const.div ((continuousAt_root hD0).const_add b)
        (by rw [root_zero hD0, add_zero]; exact hb.ne')
    have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have e : b / (b + root (n : ℝ) 0) = 1 := by rw [root_zero hD0, add_zero, div_self hb.ne']
    rw [e] at h
    exact h

/-- `I(c) → 0` as `c → ∞`. -/
theorem tendsto_bernI_atTop (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) :
    Tendsto (bernI n m) atTop (𝓝 0) := by
  have hD0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have key := tendsto_integral_filter_of_dominated_convergence (μ := m) (l := (atTop : Filter ℝ))
    (F := fun c b => b / (b + root (n : ℝ) c)) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    ?_ ?_ (integrable_const 1) ?_
  · have e : ∫ _ : ℝ, (0 : ℝ) ∂m = 0 := by simp
    rw [e] at key
    exact key
  · exact Eventually.of_forall fun c => (measurable_bernIntegrand n c).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with c hc
    filter_upwards [bernIntegrand_mem (n := n) hm hc] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  · filter_upwards [hm] with b hb
    have h1 : Tendsto (fun c : ℝ => root (n : ℝ) c) atTop atTop :=
      tendsto_rpow_atTop (one_div_pos.2 hD0)
    have h2 : Tendsto (fun c : ℝ => b + root (n : ℝ) c) atTop atTop :=
      tendsto_atTop_add_const_left _ b h1
    exact h2.const_div_atTop b

/-- **`E'(0⁺) = -(β + m(ℝ))`** for the Bernstein density (Theorem `ex:bernstein`). -/
theorem slopeZero_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    slopeZero (bernstein n β m) = ((-(β + m.real univ) : ℝ) : EReal) := by
  have t1 := (isEnergyDensity_bernstein hn hm β).tendsto_quotient_zero
  have h3 : Tendsto (fun c : ℝ => -(β + bernI n m c)) (𝓝[>] 0) (𝓝 (-(β + m.real univ))) :=
    ((tendsto_bernI_zero hn hm).const_add β).neg
  have t2 : Tendsto (fun c : ℝ => ((bernstein n β m c / c : ℝ) : EReal)) (𝓝[>] 0)
      (𝓝 ((-(β + m.real univ) : ℝ) : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto _).comp h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c hc
    have hc' : (0 : ℝ) < c := hc
    simp only [Function.comp_apply]
    rw [bernstein_eq hn hm β hc'.le, mul_div_assoc, div_self hc'.ne', mul_one]
  exact tendsto_nhds_unique t1 t2

/-- **`E'_∞ = -β`** for the Bernstein density (Theorem `ex:bernstein`). -/
theorem slopeInf_bernstein (hn : n ≠ 0) (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) :
    slopeInf (bernstein n β m) = ((-β : ℝ) : EReal) := by
  have t1 := (isEnergyDensity_bernstein hn hm β).tendsto_quotient_atTop
  have h3 : Tendsto (fun c : ℝ => -(β + bernI n m c)) atTop (𝓝 (-(β + 0))) :=
    ((tendsto_bernI_atTop hn hm).const_add β).neg
  have e : -(β + 0) = -β := by ring
  rw [e] at h3
  have t2 : Tendsto (fun c : ℝ => ((bernstein n β m c / c : ℝ) : EReal)) atTop
      (𝓝 ((-β : ℝ) : EReal)) := by
    refine ((continuous_coe_real_ereal.tendsto _).comp h3).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    simp only [Function.comp_apply]
    rw [bernstein_eq hn hm β hc.le, mul_div_assoc, div_self hc.ne', mul_one]
  exact tendsto_nhds_unique t1 t2

/-- **Theorem `ex:bernstein` on both spaces, at interface level.**  If `𝓔` is the internal
energy with the Bernstein density (interface `IsInternalEnergy`), then `𝓔` is strongly
geodesically `-2(β + m(ℝ))`-convex on `(M, HK)` and strongly geodesically
`-2 m(ℝ)`-convex on `(P, SHK)`. -/
theorem ex_bernstein_consequences {M P : Type*} [MetricSpace M] [MetricSpace P]
    {H : HKSpace M} {S : H.Sphere P} [Nonempty P] {𝓔 : M → EReal} (hn : n ≠ 0)
    (hm : ∀ᵐ b ∂m, 0 < b) (β : ℝ) (h : IsInternalEnergy S n (bernstein n β m) 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2 * (β + m.real univ)) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2 * m.real univ) := by
  have h1 := tr_consequences h (lmsCondition_bernstein hn hm β)
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 (-β) (by rw [slopeInf_bernstein hn hm β])
  have e : -2 * (β + m.real univ) - 2 * -β = -2 * m.real univ := by ring
  rw [e] at h2
  exact h2

end Bernstein

end EVIPaper.Sec4
