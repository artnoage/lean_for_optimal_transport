module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Chapter 1.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib

/-!
# AGS Chapter 1.1: absolutely continuous curves and the metric derivative

* `IsACp p v I` : Definition 1.1.1 — the curve `v` is in `AC^p(I; X)`.
* `metricDeriv v t` : the metric derivative `|v'|(t)`, defined as the `limsup` of the
  difference quotients `d(v s, v t) / |s - t|` as `s → t`, with values in `[0, ∞]`.
* Theorem 1.1.2 (`IsACp.ae_tendsto_metricDeriv`, `IsACp.ae_tendsto_dist_div`,
  `metricDeriv_le_ofReal_of_memLp`, `metricDeriv_le_of_memLp`, `IsACp.memLp_metricDeriv`,
  `IsACp.dist_le_integral_metricDeriv`): for an `AC^p` curve the
  limit of the difference quotients exists a.e., the metric derivative is in `Lp`, it is
  admissible in (1.1.1) and it is minimal among admissible functions.

## Representation

`X` is a pseudometric space (the book: a complete metric space; completeness is not used
here). A curve is a total function `v : ℝ → X`; the time set is any `I : Set ℝ` with
`I.OrdConnected`, i.e. any interval (the book: an open interval `(a, b)`, possibly unbounded).
"For a.e. `t ∈ I`" is written `∀ᵐ t, t ∈ I → …`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [PseudoMetricSpace X]

/-- **Definition 1.1.1 (AGS).** `v ∈ AC^p(I; X)`: there is `m ∈ Lp(I)` with
`d(v s, v t) ≤ ∫_s^t m` for all `s ≤ t` in `I`. The case `p = 1` is `AC(I; X)`. -/
def IsACp (p : ℝ≥0∞) (v : ℝ → X) (I : Set ℝ) : Prop :=
  ∃ m : ℝ → ℝ, MemLp m p (volume.restrict I) ∧
    ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, m r

/-- **The metric derivative** `|v'|(t) = limsup_{s → t} d(v s, v t) / |s - t|` (AGS (1.1.3),
where it is a limit; Theorem 1.1.2 shows that the limit exists a.e. on `AC^p` curves). -/
noncomputable def metricDeriv (v : ℝ → X) (t : ℝ) : ℝ≥0∞ :=
  limsup (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t)

/-! ### Elementary facts about intervals of `ℝ` -/

/-- Almost every point of an interval is an interior point. -/
theorem _root_.Set.OrdConnected.ae_mem_interior {I : Set ℝ} (hI : I.OrdConnected) :
    ∀ᵐ t, t ∈ I → t ∈ interior I := by
  have hsub : I \ interior I ⊆ {x | IsLeast I x} ∪ {x | IsGreatest I x} := by
    intro t ⟨htI, htint⟩
    by_contra h
    simp only [mem_union, mem_ofPred_eq, IsLeast, IsGreatest, htI, true_and, not_or,
      mem_lowerBounds, mem_upperBounds, not_forall, not_le] at h
    obtain ⟨⟨a, haI, hat⟩, ⟨b, hbI, htb⟩⟩ := h
    exact htint (mem_interior_iff_mem_nhds.2 <|
      mem_of_superset (Ioo_mem_nhds hat htb) (Ioo_subset_Icc_self.trans (hI.out haI hbI)))
  have hnull : volume (I \ interior I) = 0 := by
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · refine Set.Subsingleton.measure_zero ?_ _
      intro x hx y hy
      exact le_antisymm (hx.2 hy.1) (hy.2 hx.1)
    · refine Set.Subsingleton.measure_zero ?_ _
      intro x hx y hy
      exact le_antisymm (hy.2 hx.1) (hx.2 hy.1)
  rw [ae_iff]
  refine measure_mono_null (fun t ht => ?_) hnull
  simp only [mem_ofPred_eq, Classical.not_imp] at ht
  exact ⟨ht.1, ht.2⟩

/-- The difference quotient in `ℝ≥0∞` agrees with the real one off the diagonal. -/
theorem edist_div_ofReal_abs {v : ℝ → X} {s t : ℝ} (h : s ≠ t) :
    edist (v s) (v t) / ENNReal.ofReal |s - t| =
      ENNReal.ofReal (dist (v s) (v t) / |s - t|) := by
  rw [edist_dist, ENNReal.ofReal_div_of_pos (abs_pos.2 (sub_ne_zero.2 h))]

/-- A real function whose increments are dominated by those of an absolutely continuous
function is absolutely continuous. -/
theorem _root_.AbsolutelyContinuousOnInterval.of_dist_le {f G : ℝ → ℝ} {a b : ℝ}
    (hG : AbsolutelyContinuousOnInterval G a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (G x) (G y)) :
    AbsolutelyContinuousOnInterval f a b := by
  rw [absolutelyContinuousOnInterval_iff] at hG ⊢
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := hG ε hε
  refine ⟨δ, hδ, fun E hE hlen => lt_of_le_of_lt ?_ (hδ' E hE hlen)⟩
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- The slope of `x ↦ d(v x, y)` is bounded by the difference quotient of `v`. -/
theorem abs_slope_dist_le (v : ℝ → X) (y : X) (s t : ℝ) :
    |slope (fun x => dist (v x) y) t s| ≤ dist (v s) (v t) / |s - t| := by
  rw [slope_def_field, abs_div]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le (v s) (v t) y) (abs_nonneg _)

/-! ### Curves whose increments are dominated by a locally integrable function

Throughout this section `g : ℝ → ℝ` is locally integrable and
`d(v s, v t) ≤ ∫_s^t g` for `s ≤ t` in the interval `I`. -/

section Dominated

variable {v : ℝ → X} {I : Set ℝ} {g : ℝ → ℝ}

theorem intervalIntegrable_of_locallyIntegrable (hg : LocallyIntegrable g volume) (a b : ℝ) :
    IntervalIntegrable g volume a b :=
  (hg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

theorem dist_le_abs_integral
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) : dist (v x) (v y) ≤ |∫ r in x..y, g r| := by
  rcases le_total x y with hxy | hyx
  · exact (h hx hy hxy).trans (le_abs_self _)
  · rw [dist_comm, intervalIntegral.integral_symm, abs_neg]
    exact (h hy hx hyx).trans (le_abs_self _)

/-- The difference quotient of `v` is bounded by the slope of the primitive of `g`. -/
theorem quot_le_slope (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {s t : ℝ} (hsI : s ∈ I) (htI : t ∈ I) (hs : s ≠ t) :
    dist (v s) (v t) / |s - t| ≤ slope (fun x => ∫ r in (0 : ℝ)..x, g r) t s := by
  have hgi := intervalIntegrable_of_locallyIntegrable hg
  rw [slope_def_field, intervalIntegral.integral_interval_sub_left (hgi 0 s) (hgi 0 t)]
  rcases lt_or_gt_of_ne hs with hst | hts
  · have h1 := h hsI htI hst.le
    have : (∫ r in t..s, g r) / (s - t) = (∫ r in s..t, g r) / (t - s) := by
      rw [intervalIntegral.integral_symm, ← neg_sub t s, neg_div_neg_eq]
    rw [this, abs_of_neg (sub_neg.2 hst), neg_sub]
    exact div_le_div_of_nonneg_right h1 (by linarith)
  · have h1 := h htI hsI hts.le
    rw [abs_of_pos (sub_pos.2 hts), dist_comm]
    exact div_le_div_of_nonneg_right h1 (by linarith)

/-- A dominating function is nonnegative a.e. on `I`. -/
theorem ae_nonneg_of_dist_le_integral (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r) :
    ∀ᵐ t, t ∈ I → 0 ≤ g t := by
  filter_upwards [hI.ae_mem_interior, LocallyIntegrable.ae_hasDerivAt_integral hg] with
    t hint hderiv htI
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (hderiv 0)) ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hint htI))] with s hs hsI
  exact (div_nonneg dist_nonneg (abs_nonneg _)).trans (quot_le_slope hg h hsI htI hs)

/-- **Minimality (AGS (1.1.4)).** If `d(v s, v t) ≤ ∫_s^t g` on `I`, then `|v'|(t) ≤ g(t)` for
a.e. `t ∈ I`. -/
theorem metricDeriv_le_of_dist_le_integral (hI : I.OrdConnected)
    (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r) :
    ∀ᵐ t, t ∈ I → metricDeriv v t ≤ ENNReal.ofReal (g t) := by
  filter_upwards [hI.ae_mem_interior, LocallyIntegrable.ae_hasDerivAt_integral hg] with
    t hint hderiv htI
  have hG := hasDerivAt_iff_tendsto_slope.1 (hderiv 0)
  have hev : (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) ≤ᶠ[𝓝[≠] t]
      (fun s => ENNReal.ofReal (slope (fun x => ∫ r in (0 : ℝ)..x, g r) t s)) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hint htI))] with s hs hsI
    rw [edist_div_ofReal_abs hs]
    exact ENNReal.ofReal_le_ofReal (quot_le_slope hg h hsI htI hs)
  calc metricDeriv v t
      ≤ limsup (fun s => ENNReal.ofReal (slope (fun x => ∫ r in (0 : ℝ)..x, g r) t s))
          (𝓝[≠] t) := limsup_le_limsup hev
    _ = ENNReal.ofReal (g t) := (ENNReal.tendsto_ofReal hG).limsup_eq

/-- Curves dominated by a locally integrable function are continuous on `I`. -/
theorem continuousOn_of_dist_le_integral (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r) :
    ContinuousOn v I := by
  intro t ht
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  have hcont : Tendsto (fun s => |∫ r in t..s, g r|) (𝓝[I] t) (𝓝 0) := by
    have := ((intervalIntegral.continuous_primitive
      (intervalIntegrable_of_locallyIntegrable hg) t).abs).tendsto t
    simp only [intervalIntegral.integral_same, abs_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hcont
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [dist_comm]
  exact dist_le_abs_integral h ht hs

/-- The distance functions `x ↦ d(v x, y)` are absolutely continuous on every compact
subinterval of `I`. -/
theorem absolutelyContinuousOnInterval_dist (hI : I.OrdConnected)
    (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    (y : X) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    AbsolutelyContinuousOnInterval (fun x => dist (v x) y) a b := by
  have hgi := intervalIntegrable_of_locallyIntegrable hg
  refine ((hgi a b).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).of_dist_le ?_
  intro x hx x' hx'
  have hxI := hI.uIcc_subset ha hb hx
  have hx'I := hI.uIcc_subset ha hb hx'
  rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left (hgi a x) (hgi a x')]
  refine (abs_dist_sub_le (v x) (v x') y).trans ?_
  rw [dist_comm]
  exact dist_le_abs_integral h hx'I hxI

/-- At a.e. point of `I`, every distance function `x ↦ d(v x, y)` has derivative bounded by `g`. -/
theorem ae_abs_deriv_dist_le (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r) :
    ∀ᵐ t, t ∈ I → ∀ y : X, |deriv (fun x => dist (v x) y) t| ≤ g t := by
  filter_upwards [hI.ae_mem_interior, LocallyIntegrable.ae_hasDerivAt_integral hg,
    ae_nonneg_of_dist_le_integral hI hg h] with t hint hderiv hnn htI y
  by_cases hd : DifferentiableAt ℝ (fun x => dist (v x) y) t
  · refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).abs
      (hasDerivAt_iff_tendsto_slope.1 (hderiv 0)) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hint htI))] with s hs hsI
    exact (abs_slope_dist_le v y s t).trans (quot_le_slope hg h hsI htI hs)
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero]
    exact hnn htI

end Dominated

/-! ### The supremum of the derivatives of the distance functions

For a countable set `C ⊆ X`, `distDerivSup v C t = sup_{y ∈ C} |d/dt d(v t, y)|`. When `C` is
dense in `v(I)` this is the function `d(t)` of the proof of AGS Theorem 1.1.2. -/

/-- `sup_{y ∈ C} |(d/dt) d(v t, y)|`, in `[0, ∞]`. -/
noncomputable def distDerivSup (v : ℝ → X) (C : Set X) (t : ℝ) : ℝ≥0∞ :=
  ⨆ y : C, ENNReal.ofReal |deriv (fun x => dist (v x) (y : X)) t|

theorem measurable_distDerivSup (v : ℝ → X) {C : Set X} (hC : C.Countable) :
    Measurable (distDerivSup v C) := by
  have := hC.to_subtype
  exact Measurable.iSup fun y =>
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (measurable_deriv _))

/-- For every `y`, `|(d/dt) d(v t, y)|` is below the lower limit of the difference quotients. -/
theorem ofReal_abs_deriv_dist_le_liminf (v : ℝ → X) (y : X) (t : ℝ) :
    ENNReal.ofReal |deriv (fun x => dist (v x) y) t| ≤
      liminf (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t) := by
  by_cases hd : DifferentiableAt ℝ (fun x => dist (v x) y) t
  · have hT : Tendsto (fun s => ENNReal.ofReal |slope (fun x => dist (v x) y) t s|) (𝓝[≠] t)
        (𝓝 (ENNReal.ofReal |deriv (fun x => dist (v x) y) t|)) :=
      ENNReal.tendsto_ofReal (hasDerivAt_iff_tendsto_slope.1 hd.hasDerivAt).abs
    rw [← hT.liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [edist_div_ofReal_abs hs]
    exact ENNReal.ofReal_le_ofReal (abs_slope_dist_le v y s t)
  · rw [deriv_zero_of_not_differentiableAt hd, abs_zero, ENNReal.ofReal_zero]
    exact zero_le

theorem distDerivSup_le_liminf (v : ℝ → X) (C : Set X) (t : ℝ) :
    distDerivSup v C t ≤
      liminf (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t) :=
  iSup_le fun y => ofReal_abs_deriv_dist_le_liminf v y t

section Dominated

variable {v : ℝ → X} {I : Set ℝ} {g : ℝ → ℝ}

theorem ae_distDerivSup_le (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    (C : Set X) : ∀ᵐ t, t ∈ I → distDerivSup v C t ≤ ENNReal.ofReal (g t) := by
  filter_upwards [ae_abs_deriv_dist_le hI hg h] with t ht htI
  exact iSup_le fun y => ENNReal.ofReal_le_ofReal (ht htI y)

theorem intervalIntegrable_distDerivSup (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {C : Set X} (hCc : C.Countable) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) :
    IntervalIntegrable (fun r => (distDerivSup v C r).toReal) volume a b := by
  refine (intervalIntegrable_of_locallyIntegrable hg a b).mono_fun
    (measurable_distDerivSup v hCc).ennreal_toReal.aestronglyMeasurable ?_
  rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_distDerivSup_le hI hg h C,
    ae_nonneg_of_dist_le_integral hI hg h] with r hr hnn hrab
  have hrI : r ∈ I := hI.uIcc_subset ha hb (uIoc_subset_uIcc hrab)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (hnn hrI)]
  exact ENNReal.toReal_le_of_le_ofReal (hnn hrI) (hr hrI)

/-- **The admissibility of `d(t)` in AGS Theorem 1.1.2:** if `C` is countable and dense in
`v(I)`, then `d(v s, v t) ≤ ∫_s^t sup_{y ∈ C} |(d/dr) d(v r, y)| dr`. -/
theorem dist_le_integral_distDerivSup (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {C : Set X} (hCc : C.Countable) (hC : v '' I ⊆ closure C)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    dist (v s) (v t) ≤ ∫ r in s..t, (distDerivSup v C r).toReal := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨y, hyC, hy⟩ := Metric.mem_closure_iff.1 (hC ⟨s, hs, rfl⟩) (ε / 2) (half_pos hε)
  have hAC := absolutelyContinuousOnInterval_dist hI hg h y hs ht
  have hFTC := hAC.integral_deriv_eq_sub
  have hbound : |∫ r in s..t, deriv (fun x => dist (v x) y) r| ≤
      ∫ r in s..t, (distDerivSup v C r).toReal := by
    refine (intervalIntegral.abs_integral_le_integral_abs hst).trans ?_
    refine intervalIntegral.integral_mono_ae_restrict hst hAC.intervalIntegrable_deriv.abs
      (intervalIntegrable_distDerivSup hI hg h hCc hs ht) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_distDerivSup_le hI hg h C] with r hr hrst
    have hrI : r ∈ I := hI.uIcc_subset hs ht (Icc_subset_uIcc hrst)
    have hfin : distDerivSup v C r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hr hrI)
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (le_iSup (fun z : C => ENNReal.ofReal |deriv (fun x => dist (v x) (z : X)) r|) ⟨y, hyC⟩)
  rw [hFTC] at hbound
  have h1 := dist_triangle_right (v s) (v t) y
  have h2 := le_abs_self (dist (v t) y - dist (v s) y)
  linarith

/-- **AGS Theorem 1.1.2, core.** For a curve dominated by a nonnegative locally integrable
`g` on `I`, and `C` countable and dense in `v(I)`: for a.e. `t ∈ I` the difference quotients
converge, and the limit `|v'|(t)` equals `sup_{y ∈ C} |(d/dt) d(v t, y)| ≤ g(t) < ∞`. -/
theorem ae_metricDeriv_eq_distDerivSup (hI : I.OrdConnected) (hg : LocallyIntegrable g volume)
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, g r)
    {C : Set X} (hCc : C.Countable) (hC : v '' I ⊆ closure C) :
    ∀ᵐ t, t ∈ I → metricDeriv v t = distDerivSup v C t ∧
      distDerivSup v C t ≤ ENNReal.ofReal (g t) ∧
      Tendsto (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t)
        (𝓝 (metricDeriv v t)) := by
  set δ : ℝ → ℝ := fun r => (distDerivSup v C r).toReal with hδ
  have hδmeas : Measurable (I.indicator δ) :=
    (measurable_distDerivSup v hCc).ennreal_toReal.indicator hI.measurableSet
  have hδloc : LocallyIntegrable (I.indicator δ) volume := by
    refine hg.mono hδmeas.aestronglyMeasurable ?_
    filter_upwards [ae_distDerivSup_le hI hg h C, ae_nonneg_of_dist_le_integral hI hg h] with
      r hr hnn
    by_cases hrI : r ∈ I
    · rw [indicator_of_mem hrI, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg (hnn hrI)]
      exact ENNReal.toReal_le_of_le_ofReal (hnn hrI) (hr hrI)
    · rw [indicator_of_notMem hrI, norm_zero]
      exact norm_nonneg _
  have hδdom : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      dist (v s) (v t) ≤ ∫ r in s..t, I.indicator δ r := by
    intro s hs t ht hst
    rw [intervalIntegral.integral_congr fun x hx => indicator_of_mem (hI.uIcc_subset hs ht hx) δ]
    exact dist_le_integral_distDerivSup hI hg h hCc hC hs ht hst
  filter_upwards [metricDeriv_le_of_dist_le_integral hI hδloc hδdom,
    ae_distDerivSup_le hI hg h C] with t hup hbd htI
  have hfin : distDerivSup v C t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbd htI)
  have hup' : metricDeriv v t ≤ distDerivSup v C t := by
    have := hup htI
    rwa [indicator_of_mem htI, hδ, ENNReal.ofReal_toReal hfin] at this
  have hlow := distDerivSup_le_liminf v C t
  have hll : liminf (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t) ≤
      metricDeriv v t := liminf_le_limsup
  have heq : metricDeriv v t = distDerivSup v C t := le_antisymm hup' (hlow.trans hll)
  refine ⟨heq, hbd htI, tendsto_of_liminf_eq_limsup ?_ rfl⟩
  exact le_antisymm hll (heq ▸ hlow)

end Dominated

/-! ### AGS Theorem 1.1.2 for `AC^p` curves -/

section ACp

variable {p : ℝ≥0∞} {v : ℝ → X} {I : Set ℝ}

/-- An `Lp(I)` function, `p ≥ 1`, extended by zero outside `I`, is locally integrable on `ℝ`. -/
theorem locallyIntegrable_indicator_of_memLp (hI : I.OrdConnected) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm : MemLp m p (volume.restrict I)) : LocallyIntegrable (I.indicator m) volume := by
  have hloc : LocallyIntegrable m (volume.restrict I) := hm.locallyIntegrable hp
  rw [locallyIntegrable_iff] at hloc ⊢
  intro K hK
  rw [IntegrableOn, integrable_indicator_iff hI.measurableSet, IntegrableOn,
    Measure.restrict_comm hI.measurableSet]
  exact hloc K hK

theorem locallyIntegrable_abs {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x => |f x|) volume :=
  hf.mono hf.aestronglyMeasurable.norm (Eventually.of_forall fun x => by simp)

/-- An admissible `m` may be replaced by `|1_I m|`, which is nonnegative and locally integrable
on `ℝ`. -/
theorem dist_le_integral_abs_indicator (hI : I.OrdConnected) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm : MemLp m p (volume.restrict I))
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, m r) :
    ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, |I.indicator m r| := by
  intro s hs t ht hst
  have hloc := locallyIntegrable_indicator_of_memLp hI hp hm
  have hint := intervalIntegrable_of_locallyIntegrable hloc s t
  refine (h hs ht hst).trans (le_of_eq_of_le ?_ (intervalIntegral.integral_mono_on hst hint
    hint.abs fun x _ => le_abs_self _))
  exact intervalIntegral.integral_congr fun x hx =>
    (indicator_of_mem (hI.uIcc_subset hs ht hx) m).symm

/-- `AC^p` curves are continuous on `I` (AGS p. 24, after (1.1.2)). -/
theorem IsACp.continuousOn (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    ContinuousOn v I := by
  obtain ⟨m, hm, h⟩ := hv
  exact continuousOn_of_dist_le_integral
    (locallyIntegrable_abs (locallyIntegrable_indicator_of_memLp hI hp hm))
    (dist_le_integral_abs_indicator hI hp hm h)

/-- The image of an interval under an `AC^p` curve is separable. -/
theorem IsACp.exists_countable_dense (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    ∃ C : Set X, C.Countable ∧ v '' I ⊆ closure C :=
  (hv.continuousOn hI hp).isSeparable_image (TopologicalSpace.IsSeparable.of_separableSpace I)

/-- **AGS Theorem 1.1.2, minimality (1.1.4).** If `m ∈ Lp(I)` is admissible for `v`, then
`|v'| ≤ m` a.e. on `I`, as extended reals (so in particular `|v'| < ∞` a.e.). -/
theorem metricDeriv_le_ofReal_of_memLp (hI : I.OrdConnected) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm : MemLp m p (volume.restrict I))
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, m r) :
    ∀ᵐ t, t ∈ I → metricDeriv v t ≤ ENNReal.ofReal (m t) := by
  have hloc := locallyIntegrable_indicator_of_memLp hI hp hm
  have h' : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      dist (v s) (v t) ≤ ∫ r in s..t, I.indicator m r := by
    intro s hs t ht hst
    rw [intervalIntegral.integral_congr fun x hx => indicator_of_mem (hI.uIcc_subset hs ht hx) m]
    exact h hs ht hst
  filter_upwards [metricDeriv_le_of_dist_le_integral hI hloc h'] with t hle htI
  simpa [indicator_of_mem htI] using hle htI

/-- **AGS Theorem 1.1.2, minimality (1.1.4), in real numbers.** If `m ∈ Lp(I)` is admissible
for `v`, then `|v'| ≤ m` a.e. on `I`. (Together with `metricDeriv_le_ofReal_of_memLp`, which
gives `|v'| < ∞` a.e., this is the book's statement.) -/
theorem metricDeriv_le_of_memLp (hI : I.OrdConnected) (hp : 1 ≤ p) {m : ℝ → ℝ}
    (hm : MemLp m p (volume.restrict I))
    (h : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, m r) :
    ∀ᵐ t, t ∈ I → (metricDeriv v t).toReal ≤ m t := by
  have hloc := locallyIntegrable_indicator_of_memLp hI hp hm
  have h' : ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
      dist (v s) (v t) ≤ ∫ r in s..t, I.indicator m r := by
    intro s hs t ht hst
    rw [intervalIntegral.integral_congr fun x hx => indicator_of_mem (hI.uIcc_subset hs ht hx) m]
    exact h hs ht hst
  filter_upwards [metricDeriv_le_ofReal_of_memLp hI hp hm h,
    ae_nonneg_of_dist_le_integral hI hloc h'] with t hle hnn htI
  have h2 := hnn htI
  rw [indicator_of_mem htI] at h2
  exact ENNReal.toReal_le_of_le_ofReal h2 (hle htI)

/-- **AGS Theorem 1.1.2, existence of the limit (1.1.3).** For `v ∈ AC^p(I; X)` and a.e.
`t ∈ I`, the difference quotients `d(v s, v t)/|s - t|` converge to `|v'|(t) < ∞`. -/
theorem IsACp.ae_tendsto_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    ∀ᵐ t, t ∈ I → metricDeriv v t < ⊤ ∧
      Tendsto (fun s => edist (v s) (v t) / ENNReal.ofReal |s - t|) (𝓝[≠] t)
        (𝓝 (metricDeriv v t)) := by
  obtain ⟨C, hCc, hC⟩ := hv.exists_countable_dense hI hp
  obtain ⟨m, hm, h⟩ := hv
  filter_upwards [ae_metricDeriv_eq_distDerivSup hI
    (locallyIntegrable_abs (locallyIntegrable_indicator_of_memLp hI hp hm))
    (dist_le_integral_abs_indicator hI hp hm h) hCc hC] with t ht htI
  obtain ⟨heq, hbd, hT⟩ := ht htI
  exact ⟨heq ▸ lt_of_le_of_lt hbd ENNReal.ofReal_lt_top, hT⟩

/-- **AGS (1.1.3) in real numbers.** For `v ∈ AC^p(I; X)` and a.e. `t ∈ I`,
`d(v s, v t)/|s - t| → |v'|(t)` as `s → t`, `s ≠ t`. -/
theorem IsACp.ae_tendsto_dist_div (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    ∀ᵐ t, t ∈ I → Tendsto (fun s => dist (v s) (v t) / |s - t|) (𝓝[≠] t)
      (𝓝 (metricDeriv v t).toReal) := by
  filter_upwards [hv.ae_tendsto_metricDeriv hI hp] with t ht htI
  obtain ⟨hfin, hT⟩ := ht htI
  refine ((ENNReal.tendsto_toReal hfin.ne).comp hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, edist_div_ofReal_abs hs]
  exact ENNReal.toReal_ofReal (div_nonneg dist_nonneg (abs_nonneg _))

/-- `|v'|` agrees a.e. on `I` with a measurable function bounded by an admissible `|m|`. -/
theorem IsACp.exists_measurable_ae_eq (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    ∃ m : ℝ → ℝ, MemLp m p (volume.restrict I) ∧
      ∃ δ : ℝ → ℝ≥0∞, Measurable δ ∧
        (∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t → dist (v s) (v t) ≤ ∫ r in s..t, (δ r).toReal) ∧
        ∀ᵐ t, t ∈ I → metricDeriv v t = δ t ∧ δ t ≤ ENNReal.ofReal |m t| := by
  obtain ⟨C, hCc, hC⟩ := hv.exists_countable_dense hI hp
  obtain ⟨m, hm, h⟩ := hv
  have hloc := locallyIntegrable_abs (locallyIntegrable_indicator_of_memLp hI hp hm)
  have hdom := dist_le_integral_abs_indicator hI hp hm h
  refine ⟨m, hm, distDerivSup v C, measurable_distDerivSup v hCc,
    fun s hs t ht hst => dist_le_integral_distDerivSup hI hloc hdom hCc hC hs ht hst, ?_⟩
  filter_upwards [ae_metricDeriv_eq_distDerivSup hI hloc hdom hCc hC] with t ht htI
  obtain ⟨heq, hbd, -⟩ := ht htI
  rw [indicator_of_mem htI] at hbd
  exact ⟨heq, hbd⟩

/-- **AGS Theorem 1.1.2, admissibility.** `|v'|` is admissible in (1.1.1). -/
theorem IsACp.dist_le_integral_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p)
    (hv : IsACp p v I) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (hst : s ≤ t) :
    dist (v s) (v t) ≤ ∫ r in s..t, (metricDeriv v r).toReal := by
  obtain ⟨m, -, δ, -, hδ, hae⟩ := hv.exists_measurable_ae_eq hI hp
  refine (hδ hs ht hst).trans (le_of_eq ?_)
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hae] with r hr hrst
  rw [(hr (hI.uIcc_subset hs ht (uIoc_subset_uIcc hrst))).1]

/-- **AGS Theorem 1.1.2, integrability.** `|v'| ∈ Lp(I)`. -/
theorem IsACp.memLp_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    MemLp (fun t => (metricDeriv v t).toReal) p (volume.restrict I) := by
  obtain ⟨m, hm, δ, hδm, -, hae⟩ := hv.exists_measurable_ae_eq hI hp
  have hae' : ∀ᵐ t ∂volume.restrict I, metricDeriv v t = δ t ∧ δ t ≤ ENNReal.ofReal |m t| :=
    (ae_restrict_iff' hI.measurableSet).2 hae
  refine hm.norm.mono' ?_ ?_
  · refine hδm.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hae'] with t ht
    rw [ht.1]
  · filter_upwards [hae'] with t ht
    rw [ht.1, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg, Real.norm_eq_abs]
    exact ENNReal.toReal_le_of_le_ofReal (abs_nonneg _) ht.2

/-- **AGS Theorem 1.1.2, summary.** `|v'|` is itself an `Lp` density witnessing `v ∈ AC^p`. -/
theorem IsACp.isACp_witness_metricDeriv (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p v I) :
    MemLp (fun t => (metricDeriv v t).toReal) p (volume.restrict I) ∧
      ∀ ⦃s⦄, s ∈ I → ∀ ⦃t⦄, t ∈ I → s ≤ t →
        dist (v s) (v t) ≤ ∫ r in s..t, (metricDeriv v r).toReal :=
  ⟨hv.memLp_metricDeriv hI hp, fun _ hs _ ht hst => hv.dist_le_integral_metricDeriv hI hp hs ht hst⟩

end ACp

end GradientFlows
