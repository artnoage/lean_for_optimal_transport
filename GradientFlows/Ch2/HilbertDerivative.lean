module

/- Part of the formalisation of L. Ambrosio, N. Gigli, G. Savaré, "Gradient Flows in Metric
   Spaces and in the Space of Probability Measures" (2nd ed., Birkhäuser 2008), Remark 1.1.3,
   Corollary 1.4.2, and Theorem 2.3.7 in Hilbert spaces.
   Written by antigravity (Google DeepMind) under the direction of Vaios Laschos. -/

public import Mathlib
public import GradientFlows.Ch1.DoublyNonlinear

/-!
# Almost-everywhere differentiability of absolutely continuous curves in Hilbert spaces

Proves that every absolutely continuous curve `u : ℝ → H` valued in an *arbitrary* (not
necessarily separable or finite-dimensional) real Hilbert space `H` is Fréchet differentiable
almost everywhere, fulfilling the Hilbert-space case of AGS Remark 1.1.3 (p. 25) and removing the
a.e.-differentiability hypothesis from Corollary 1.4.2 (p. 35) and Theorem 2.3.7 in Hilbert spaces.

## Proof outline
On a compact interval `[a, b]`, the image `K = u([a, b])` is compact and hence separable, so its
closed linear span `V ⊆ H` is a separable real Hilbert space and admits a countable orthonormal
Hilbert basis `{e_i}_{i ∈ w}`. Each coordinate `c_i(t) = ⟪e_i, u(t)⟫` is real-valued and
absolutely continuous on `[a, b]`. At a.e. `t ∈ (a, b)`, every `c_i` is differentiable and Bessel's
inequality bounds `∑_{i ∈ s} (c_i'(t))² ≤ |u'|(t)²`, defining a vector `w(t) ∈ V` with
`‖w(t)‖ ≤ |u'|(t)`. Partial sums of `∑ c_i'(t) e_i` yield strong measurability, hence Bochner
integrability of `w` on `[a, b]`. Projecting onto each `e_i` gives
`u(t) - u(a) = ∫_a^t w(r) dr` for all `t ∈ [a, b]`, and Mathlib's vector-valued Lebesgue
differentiation theorem (`IntervalIntegrable.ae_hasDerivAt_integral`) yields `HasDerivAt u (w t) t`
for a.e. `t ∈ (a, b)`.

## Main theorems
* `GradientFlows.IsACp.ae_differentiableAt_Icc_hilbert` — a.e. differentiability on `[a, b]`.
* `GradientFlows.IsACp.ae_differentiableAt_hilbert` — a.e. differentiability on any `OrdConnected`
  set `I`.
* `GradientFlows.isACp_iff_ae_differentiableAt_memLp_integral_hilbert` — **AGS Remark 1.1.3
  ((1.1.5))** for arbitrary real Hilbert spaces.
* `GradientFlows.IsACp.ae_metricDeriv_eq_norm_deriv_hilbert` — **AGS (1.1.6)** for arbitrary real
  Hilbert spaces.
* `GradientFlows.IsACp.ae_differentiableAt_Ioi_hilbert` — a.e. differentiability on `(0, ∞)` for
  locally `AC^p` curves.
* `GradientFlows.IsCurveOfMaximalSlope.hilbert_gradient_flow_unconditional` — **AGS Corollary
  1.4.2** (`u'(t) = -∂°φ(u(t))` a.e. on open `I`) in any real Hilbert space, with no a.e.
  differentiability assumption.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology EVIPaper.Sec2
open scoped ENNReal NNReal RealInnerProductSpace

section HilbertAC

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The closed linear span of a separable set in a real Hilbert space is separable. -/
private theorem separableSpace_closedSpan_of_isSeparable {K : Set H}
    (hK : TopologicalSpace.IsSeparable K) :
    TopologicalSpace.SeparableSpace ((Submodule.span ℝ K).topologicalClosure : Set H) := by
  obtain ⟨S, hS_count, hK_sub⟩ := hK
  have : Countable S := hS_count.to_subtype
  let evalQ : (S →₀ ℚ) → H := fun f => f.sum fun x q => (q : ℝ) • (x : H)
  let Q : Set H := Set.range evalQ
  have hQ_count : Q.Countable := Set.countable_range evalQ
  have hS_sub_cl : S ⊆ closure Q := by
    intro x hx
    refine subset_closure ⟨Finsupp.single ⟨x, hx⟩ (1 : ℚ), ?_⟩
    simp [evalQ]
  have hK_sub_cl : K ⊆ closure Q :=
    hK_sub.trans (closure_minimal hS_sub_cl isClosed_closure)
  have hQ_add : ∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ Q := by
    rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    refine ⟨f + g, ?_⟩
    dsimp only [evalQ]
    rw [Finsupp.sum_add_index']
    · intro x; simp
    · intro x q₁ q₂; rw [Rat.cast_add, add_smul]
  have hQ_rat_smul : ∀ (q : ℚ), ∀ a ∈ Q, (q : ℝ) • a ∈ Q := by
    rintro q _ ⟨f, rfl⟩
    refine ⟨q • f, ?_⟩
    dsimp only [evalQ]
    rw [Finsupp.smul_sum]
    have hsmul : (q • f).sum (fun x r => (r : ℝ) • (x : H)) =
        f.sum (fun x r => ((q * r : ℚ) : ℝ) • (x : H)) := by
      rw [Finsupp.sum_of_support_subset _ Finsupp.support_smul _ (by simp)]
      rfl
    rw [hsmul]
    refine Finsupp.sum_congr fun x _ => ?_
    rw [Rat.cast_mul, mul_smul]
  have hcl_zero : (0 : H) ∈ closure Q := subset_closure ⟨0, by simp [evalQ]⟩
  have hcl_add : ∀ a ∈ closure Q, ∀ b ∈ closure Q, a + b ∈ closure Q := by
    intro a ha b hb
    have hmem : (a, b) ∈ closure (Q ×ˢ Q) := by
      rw [closure_prod_eq]; exact ⟨ha, hb⟩
    have hcont : Continuous (fun p : H × H => p.1 + p.2) := continuous_fst.add continuous_snd
    have him := image_closure_subset_closure_image hcont ⟨(a, b), hmem, rfl⟩
    refine closure_mono ?_ him
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    exact hQ_add x hx y hy
  have hcl_smul : ∀ (r : ℝ), ∀ a ∈ closure Q, r • a ∈ closure Q := by
    intro r a ha
    have hr_cl : r ∈ closure (Set.range ((↑) : ℚ → ℝ)) :=
      (Rat.denseRange_cast (𝕜 := ℝ)).closure_eq ▸ mem_univ r
    have hmem : (r, a) ∈ closure ((Set.range ((↑) : ℚ → ℝ)) ×ˢ Q) := by
      rw [closure_prod_eq]; exact ⟨hr_cl, ha⟩
    have hcont : Continuous (fun p : ℝ × H => p.1 • p.2) := continuous_fst.smul continuous_snd
    have him := image_closure_subset_closure_image hcont ⟨(r, a), hmem, rfl⟩
    refine closure_mono ?_ him
    rintro _ ⟨⟨c, x⟩, ⟨⟨q, rfl⟩, hx⟩, rfl⟩
    exact hQ_rat_smul q x hx
  let M : Submodule ℝ H :=
    { carrier := closure Q
      add_mem' := fun ha hb => hcl_add _ ha _ hb
      zero_mem' := hcl_zero
      smul_mem' := fun r _ ha => hcl_smul r _ ha }
  have hspan_le : Submodule.span ℝ K ≤ M := Submodule.span_le.2 hK_sub_cl
  have hV_sub : ((Submodule.span ℝ K).topologicalClosure : Set H) ⊆ closure Q :=
    closure_minimal hspan_le isClosed_closure
  have hcl_sep : TopologicalSpace.IsSeparable (closure Q) := hQ_count.isSeparable.closure
  have hV_sep : TopologicalSpace.IsSeparable ((Submodule.span ℝ K).topologicalClosure : Set H) :=
    hcl_sep.mono hV_sub
  exact hV_sep.separableSpace

/-- Every orthonormal family in a separable Hilbert space is countable. -/
private theorem countable_of_orthonormal_of_separable {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [TopologicalSpace.SeparableSpace V]
    {w : Type*} {e : w → V} (he : Orthonormal ℝ e) : Countable w := by
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense V
  have : Countable D := hD_count.to_subtype
  have hne : ∀ i : w, ∃ d : D, (d : V) ∈ Metric.ball (e i) (1 / 2) := by
    intro i
    obtain ⟨x, hx_ball, hx_D⟩ :=
      hD_dense.inter_open_nonempty _ Metric.isOpen_ball
        ⟨e i, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩
    exact ⟨⟨x, hx_D⟩, hx_ball⟩
  choose f hf using hne
  refine Function.Injective.countable (f := f) ?_
  intro i j hij
  by_contra hne_ij
  have hdist_ij : dist (e i) (e j) = Real.sqrt 2 := by
    rw [dist_eq_norm]
    have hsq : ‖e i - e j‖ ^ 2 = 2 := by
      rw [norm_sub_sq_real, he.1 i, he.1 j, he.2 hne_ij]
      norm_num
    have hnn : 0 ≤ ‖e i - e j‖ := norm_nonneg _
    rw [← Real.sqrt_sq hnn, hsq]
  have h1 : dist (f i : V) (e i) < 1 / 2 := Metric.mem_ball.1 (hf i)
  have h2 : dist (f j : V) (e j) < 1 / 2 := Metric.mem_ball.1 (hf j)
  rw [hij] at h1
  have htri : dist (e i) (e j) < 1 := by
    calc dist (e i) (e j) ≤ dist (e i) (f j : V) + dist (f j : V) (e j) := dist_triangle _ _ _
      _ = dist (f j : V) (e i) + dist (f j : V) (e j) := by rw [dist_comm]
      _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
      _ = 1 := by norm_num
  rw [hdist_ij] at htri
  have hlt2 : (Real.sqrt 2) ^ 2 < 1 ^ 2 := by nlinarith [Real.sqrt_nonneg 2]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hlt2
  norm_num at hlt2

/-- Core theorem on a separable closed Hilbert subspace `V ⊆ H`: keeps `V` abstract so typeclass
synthesis stays fast. -/
private theorem ae_differentiableAt_Icc_of_separable_subspace {u : ℝ → H} {a b : ℝ} (hab : a < b)
    (hu : IsACp 1 u (Icc a b)) (V : Submodule ℝ H) [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V] (hu_memV : ∀ t ∈ Icc a b, u t ∈ V) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ u t := by
  -- Step 1: Countable Hilbert basis `e : HilbertBasis w ℝ V`
  obtain ⟨w, e, -⟩ := exists_hilbertBasis ℝ V
  have : Countable w := countable_of_orthonormal_of_separable e.orthonormal
  have he_orthH : Orthonormal ℝ (fun i : w => (e i : H)) := by
    refine ⟨fun i => ?_, fun {i j} hij => ?_⟩
    · simpa using e.orthonormal.1 i
    · simpa using e.orthonormal.2 hij
  -- Step 2: Coordinate functions `c i t = ⟪(e i : H), u t⟫` are AC on `[a, b]`
  let c : w → ℝ → ℝ := fun i t => ⟪(e i : H), u t⟫
  have hu_ac : AbsolutelyContinuousOnInterval u a b :=
    hu.absolutelyContinuousOnInterval ordConnected_Icc le_rfl
      (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le)
  have hc_ac : ∀ i : w, AbsolutelyContinuousOnInterval (c i) a b := fun i =>
    (innerSL ℝ (e i : H)).lipschitzWith.comp_absolutelyContinuousOnInterval hu_ac
  -- Step 3: At a.e. `t ∈ (a, b)`, every `c i` is differentiable and Bessel's inequality holds
  have hae_diff_c : ∀ᵐ t, t ∈ Ioo a b → ∀ i : w, DifferentiableAt ℝ (c i) t := by
    have hall : ∀ i : w, ∀ᵐ t, t ∈ Ioo a b → DifferentiableAt ℝ (c i) t := fun i => by
      have h1 := (hc_ac i).ae_differentiableAt
      rw [uIcc_of_le hab.le] at h1
      filter_upwards [h1] with t ht htIoo using ht (Ioo_subset_Icc_self htIoo)
    filter_upwards [ae_all_iff.2 hall] with t ht htIoo i using ht i htIoo
  have hae_good : ∀ᵐ t, t ∈ Ioo a b →
      (∀ i : w, DifferentiableAt ℝ (c i) t) ∧
      Tendsto (fun s => dist (u s) (u t) / |s - t|) (𝓝[≠] t) (𝓝 (metricDeriv u t).toReal) := by
    filter_upwards [hae_diff_c, hu.ae_tendsto_dist_div ordConnected_Icc le_rfl] with t h1 h2 ht
    exact ⟨h1 ht, h2 (Ioo_subset_Icc_self ht)⟩
  have hbessel : ∀ t, (∀ i : w, DifferentiableAt ℝ (c i) t) →
      Tendsto (fun s => dist (u s) (u t) / |s - t|) (𝓝[≠] t) (𝓝 (metricDeriv u t).toReal) →
      ∀ F : Finset w, ∑ i ∈ F, ‖deriv (c i) t‖ ^ (2 : ℝ) ≤ (metricDeriv u t).toReal ^ 2 := by
    intro t hdc hmd F
    have hT_lhs : Tendsto (fun s => ∑ i ∈ F, (slope (c i) t s) ^ 2) (𝓝[≠] t)
        (𝓝 (∑ i ∈ F, (deriv (c i) t) ^ 2)) :=
      tendsto_finsetSum F fun i _ => ((hasDerivAt_iff_tendsto_slope.1 (hdc i).hasDerivAt).pow 2)
    have hT_rhs : Tendsto (fun s => (dist (u s) (u t) / |s - t|) ^ 2) (𝓝[≠] t)
        (𝓝 ((metricDeriv u t).toReal ^ 2)) := hmd.pow 2
    have hle_ev : (fun s => ∑ i ∈ F, (slope (c i) t s) ^ 2) ≤ᶠ[𝓝[≠] t]
        (fun s => (dist (u s) (u t) / |s - t|) ^ 2) := by
      filter_upwards [self_mem_nhdsWithin] with s (hst : s ≠ t)
      set v : H := (s - t)⁻¹ • (u s - u t)
      have hterm : ∀ i : w, (slope (c i) t s) ^ 2 = ‖⟪(e i : H), v⟫‖ ^ 2 := fun i => by
        rw [slope_def_field, Real.norm_eq_abs, sq_abs]
        congr 1
        dsimp only [c, v]
        rw [inner_smul_right, inner_sub_right, div_eq_inv_mul]
      simp_rw [hterm]
      have hb := he_orthH.sum_inner_products_le (s := F) v
      have hv_norm : ‖v‖ = dist (u s) (u t) / |s - t| := by
        dsimp only [v]
        rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm, inv_mul_eq_div]
      rwa [hv_norm] at hb
    have hlim := le_of_tendsto_of_tendsto hT_lhs hT_rhs hle_ev
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hlim
  -- Step 4: Construct an opaque candidate derivative `wVec : ℝ → V` via `e.repr.symm`
  have hmemℓp : ∀ t, (∀ F : Finset w, ∑ i ∈ F, ‖deriv (c i) t‖ ^ (2 : ℝ) ≤
      (metricDeriv u t).toReal ^ 2) → Memℓp (fun i : w => deriv (c i) t) 2 := fun t hF =>
    memℓp_gen' (p := 2) (C := (metricDeriv u t).toReal ^ 2) (by simpa using hF)
  obtain ⟨wVec, hwVec_good⟩ : ∃ wVec : ℝ → V, ∀ᵐ t, t ∈ Ioo a b →
      (∀ i : w, ⟪e i, wVec t⟫ = deriv (c i) t) ∧
      ‖(wVec t : H)‖ ≤ (metricDeriv u t).toReal ∧
      HasSum (fun i : w => deriv (c i) t • (e i : H)) (wVec t : H) := by
    classical
    refine ⟨fun t => if h : Memℓp (fun i : w => deriv (c i) t) 2 then
        e.repr.symm ⟨fun i => deriv (c i) t, h⟩ else 0, ?_⟩
    filter_upwards [hae_good] with t hgt ht
    have hF := hbessel t (hgt ht).1 (hgt ht).2
    have hmem := hmemℓp t hF
    have hw_eq : (if h : Memℓp (fun i : w => deriv (c i) t) 2 then
        e.repr.symm ⟨fun i => deriv (c i) t, h⟩ else 0) =
        e.repr.symm ⟨fun i => deriv (c i) t, hmem⟩ := dite_eq_left hmem
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [hw_eq, ← e.repr_apply_apply]
      simp
    · rw [hw_eq]
      change ‖e.repr.symm ⟨fun i => deriv (c i) t, hmem⟩‖ ≤ (metricDeriv u t).toReal
      rw [LinearIsometryEquiv.norm_map]
      have hsq : ‖(⟨fun i : w => deriv (c i) t, hmem⟩ : lp (fun _ : w => ℝ) 2)‖ ^ 2 ≤
          (metricDeriv u t).toReal ^ 2 := by
        have h1 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
          (⟨fun i : w => deriv (c i) t, hmem⟩ : lp (fun _ : w => ℝ) 2)
        simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1
        rw [h1]
        refine Real.tsum_le_of_sum_le (fun i => sq_nonneg _) fun F => ?_
        simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hF F
      nlinarith [norm_nonneg (⟨fun i : w => deriv (c i) t, hmem⟩ : lp (fun _ : w => ℝ) 2),
        (ENNReal.toReal_nonneg : (0 : ℝ) ≤ (metricDeriv u t).toReal)]
    · rw [hw_eq]
      have hhsV := e.hasSum_repr_symm ⟨fun i => deriv (c i) t, hmem⟩
      exact V.subtypeL.hasSum hhsV
  -- Step 5: Strong measurability & interval integrability of `t ↦ (wVec t : H)` on `a..b`
  have hw_aestrong : AEStronglyMeasurable (fun t => (wVec t : H)) (volume.restrict (Ioc a b)) := by
    classical
    let _ : Encodable w := Encodable.ofCountable w
    let F : ℕ → Finset w := fun n =>
      (Finset.range n).biUnion fun k => (Encodable.decode (α := w) k).toFinset
    have hF_cov : ∀ i : w, ∃ N : ℕ, ∀ n ≥ N, i ∈ F n := fun i =>
      ⟨Encodable.encode i + 1, fun n hn => by
        refine Finset.mem_biUnion.2
          ⟨Encodable.encode i, Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hn), ?_⟩
        simp [Encodable.encodek]⟩
    have hpart_m : ∀ n : ℕ, AEStronglyMeasurable
        (fun t => ∑ i ∈ F n, deriv (c i) t • (e i : H)) (volume.restrict (Ioc a b)) := fun n => by
      refine Finset.aestronglyMeasurable_fun_sum (F n) fun i _ => ?_
      have hi_int : IntegrableOn (deriv (c i)) (Ioc a b) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 (hc_ac i).intervalIntegrable_deriv
      exact hi_int.aestronglyMeasurable.smul_const (e i : H)
    refine aestronglyMeasurable_of_tendsto_ae atTop hpart_m ?_
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
      have hne_b : ∀ᵐ t, t ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_b] with t ht htb
      exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    filter_upwards [ae_restrict_of_ae hwVec_good, hae_Ioo] with t hgood ht
    have hhs := (hgood ht).2.2
    rw [HasSum, SummationFilter.unconditional_filter] at hhs
    refine hhs.comp ?_
    rw [tendsto_atTop_atTop]
    intro s
    have hcov_s : ∃ N : ℕ, ∀ i ∈ s, i ∈ F N := by
      choose N hN using hF_cov
      refine ⟨s.sup N, fun i hi => hN i (s.sup N) (Finset.le_sup hi)⟩
    obtain ⟨N, hN⟩ := hcov_s
    refine ⟨N, fun n hn => ?_⟩
    intro i hi
    have hmono : F N ⊆ F n := by
      dsimp only [F]
      exact Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono hn)
    exact hmono (hN i hi)
  have hw_int : IntervalIntegrable (fun t => (wVec t : H)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hmi : IntegrableOn (fun r => (metricDeriv u r).toReal) (Ioc a b) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1
        (hu.intervalIntegrable_metricDeriv ordConnected_Icc le_rfl
          (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le))
    refine hmi.mono' hw_aestrong ?_
    have hae_Ioo : ∀ᵐ t ∂(volume.restrict (Ioc a b)), t ∈ Ioo a b := by
      have hne_b : ∀ᵐ t, t ≠ b := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_b] with t ht htb
      exact ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    filter_upwards [ae_restrict_of_ae hwVec_good, hae_Ioo] with t hgood ht
    exact (hgood ht).2.1
  -- Step 6: Show `u t = u a + ∫ r in a..t, (wVec r : H)` for all `t ∈ Icc a b`
  have hw_intV : IntervalIntegrable wVec volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
    have hI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).1 hw_int
    have hproj : IntegrableOn (fun r => V.orthogonalProjectionOnto (wVec r : H)) (Ioc a b) :=
      V.orthogonalProjectionOnto.integrable_comp hI
    refine hproj.congr_fun (fun r _ => ?_) measurableSet_Ioc
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (wVec r)
  have hfund : ∀ t ∈ Icc a b, u t = u a + ∫ r in a..t, (wVec r : H) := by
    intro t ht
    have hsubV : (⟨u t, hu_memV t ht⟩ : V) - ⟨u a, hu_memV a (left_mem_Icc.2 hab.le)⟩ =
        ∫ r in a..t, wVec r := by
      apply e.repr.injective
      ext i
      rw [e.repr_apply_apply, e.repr_apply_apply]
      have hcomm : ⟪e i, ∫ r in a..t, wVec r⟫ = ∫ r in a..t, ⟪e i, wVec r⟫ := by
        let L : V →L[ℝ] ℝ := innerSL ℝ (e i)
        change L (∫ r in a..t, wVec r) = ∫ r in a..t, L (wVec r)
        exact (L.intervalIntegral_comp_comm
          (hw_intV.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])))).symm
      rw [hcomm]
      have hae_eq : ∀ᵐ r, r ∈ uIoc a t → ⟪e i, wVec r⟫ = deriv (c i) r := by
        have hne_b : ∀ᵐ r, r ≠ b := by simp [ae_iff, measure_singleton]
        filter_upwards [hwVec_good, hne_b] with r hgood hrb hr
        rw [uIoc_of_le ht.1] at hr
        exact (hgood ⟨hr.1, lt_of_le_of_ne (hr.2.trans ht.2) hrb⟩).1 i
      rw [intervalIntegral.integral_congr_ae hae_eq]
      have hac_at : AbsolutelyContinuousOnInterval (c i) a t :=
        (hc_ac i).mono (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le]))
      rw [hac_at.integral_deriv_eq_sub]
      change ⟪(e i : H), u t - u a⟫ = ⟪(e i : H), u t⟫ - ⟪(e i : H), u a⟫
      rw [inner_sub_right]
    have hcoe := congrArg (fun v : V => (v : H)) hsubV
    have hcomm_sub : ((∫ r in a..t, wVec r : V) : H) = ∫ r in a..t, (wVec r : H) :=
      (V.subtypeL.intervalIntegral_comp_comm
        (hw_intV.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])))).symm
    rw [hcomm_sub] at hcoe
    change u t - u a = ∫ r in a..t, (wVec r : H) at hcoe
    rw [← hcoe, add_sub_cancel]
  -- Step 7: Apply vector-valued Lebesgue differentiation theorem
  have hLDT := hw_int.ae_hasDerivAt_integral
  rw [uIcc_of_le hab.le] at hLDT
  have hne_a : ∀ᵐ t, t ≠ a := by simp [ae_iff, measure_singleton]
  have hne_b : ∀ᵐ t, t ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hLDT,
    ae_restrict_of_ae hne_a, ae_restrict_of_ae hne_b] with t ht hderiv hta htb
  have htIoo : t ∈ Ioo a b := ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
  have hd_int : HasDerivAt (fun x => u a + ∫ r in a..x, (wVec r : H)) (wVec t : H) t :=
    (hderiv ht a (left_mem_Icc.2 hab.le)).const_add (u a)
  have hev : u =ᶠ[𝓝 t] fun x => u a + ∫ r in a..x, (wVec r : H) :=
    Filter.eventually_of_mem (Icc_mem_nhds htIoo.1 htIoo.2) hfund
  exact (hd_int.congr_of_eventuallyEq hev).differentiableAt

/-- **A.e. differentiability of `AC` curves on `[a, b]` in an arbitrary real Hilbert space `H`:**
if `u : ℝ → H` is `IsACp 1 u (Icc a b)`, then `u` is differentiable a.e. on `[a, b]`. -/
theorem IsACp.ae_differentiableAt_Icc_hilbert {u : ℝ → H} {a b : ℝ}
    (hu : IsACp 1 u (Icc a b)) :
    ∀ᵐ t ∂(volume.restrict (Icc a b)), DifferentiableAt ℝ u t := by
  rcases le_or_gt b a with hba | hab
  · rcases eq_or_lt_of_le hba with hba' | hlt
    · rw [hba']
      have h0 : volume (Icc a a) = 0 := by simp
      rw [Measure.restrict_eq_zero.2 h0]; simp
    · rw [Icc_eq_empty_of_lt hlt, Measure.restrict_empty]; simp
  have hu_cont : ContinuousOn u (Icc a b) := hu.continuousOn ordConnected_Icc le_rfl
  have hK_comp : IsCompact (u '' Icc a b) := isCompact_Icc.image_of_continuousOn hu_cont
  have : CompleteSpace ((Submodule.span ℝ (u '' Icc a b)).topologicalClosure) :=
    (Submodule.span ℝ (u '' Icc a b)).isClosed_topologicalClosure.completeSpace_coe
  have : TopologicalSpace.SeparableSpace ((Submodule.span ℝ (u '' Icc a b)).topologicalClosure) :=
    separableSpace_closedSpan_of_isSeparable hK_comp.isSeparable
  exact ae_differentiableAt_Icc_of_separable_subspace hab hu
    (Submodule.span ℝ (u '' Icc a b)).topologicalClosure
    fun t ht => Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_image_of_mem u ht))

/-- **A.e. differentiability of `AC^p` curves on any `OrdConnected` interval `I` in an arbitrary
real Hilbert space `H` (AGS Remark 1.1.3, Hilbert case).** -/
theorem IsACp.ae_differentiableAt_hilbert {p : ℝ≥0∞} (hp1 : 1 ≤ p) {u : ℝ → H} {I : Set ℝ}
    (hI : I.OrdConnected) (hu : IsACp p u I) :
    ∀ᵐ t ∂(volume.restrict I), DifferentiableAt ℝ u t := by
  obtain ⟨m, hm, hdist⟩ := hu
  have hall : ∀ q : ℚ × ℚ, ∀ᵐ t, Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ I →
      t ∈ Icc (q.1 : ℝ) (q.2 : ℝ) → DifferentiableAt ℝ u t := by
    rintro ⟨q₁, q₂⟩
    by_cases hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I
    · by_cases hle : (q₁ : ℝ) ≤ (q₂ : ℝ)
      · have hac1 : IsACp 1 u (Icc (q₁ : ℝ) (q₂ : ℝ)) := by
          have : IsFiniteMeasure (volume.restrict (Icc (q₁ : ℝ) (q₂ : ℝ))) :=
            ⟨by simp [Real.volume_Icc]⟩
          exact ⟨m, (hm.mono_measure (Measure.restrict_mono hsub le_rfl)).mono_exponent hp1,
            fun s hs t ht hst => hdist (hsub hs) (hsub ht) hst⟩
        have hdiff := (ae_restrict_iff' measurableSet_Icc).1 hac1.ae_differentiableAt_Icc_hilbert
        filter_upwards [hdiff] with t ht _ htIcc using ht htIcc
      · filter_upwards with t _ htIcc
        exact absurd (htIcc.1.trans htIcc.2) hle
    · filter_upwards with t hsub'
      exact absurd hsub' hsub
  have hsub_end : I \ interior I ⊆ {x ∈ I | ∀ y ∈ I, x ≤ y} ∪ {x ∈ I | ∀ y ∈ I, y ≤ x} := by
    intro x ⟨hxI, hxnot⟩
    by_contra hnot
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨h1, h2⟩ := hnot
    obtain ⟨a, haI, hax⟩ := h1 hxI
    obtain ⟨b, hbI, hxb⟩ := h2 hxI
    have hIoo : Ioo a b ⊆ I := Ioo_subset_Icc_self.trans (hI.out haI hbI)
    exact hxnot (mem_interior.2 ⟨Ioo a b, hIoo, isOpen_Ioo, ⟨hax, hxb⟩⟩)
  have hmin_ss : {x ∈ I | ∀ y ∈ I, x ≤ y}.Subsingleton :=
    fun x hx y hy => le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hmax_ss : {x ∈ I | ∀ y ∈ I, y ≤ x}.Subsingleton :=
    fun x hx y hy => le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
  have hbd_zero : volume (I \ interior I) = 0 :=
    measure_mono_null hsub_end (Set.Countable.measure_zero (hmin_ss.countable.union hmax_ss.countable) _)
  have hae_int : ∀ᵐ t ∂(volume.restrict I), t ∈ interior I := by
    rw [ae_restrict_iff' hI.measurableSet]
    have hnull : ∀ᵐ t, t ∉ I \ interior I := by
      rw [ae_iff]
      convert hbd_zero using 2
      ext t; simp
    filter_upwards [hnull] with t ht htI
    by_contra hnot
    exact ht ⟨htI, hnot⟩
  filter_upwards [ae_restrict_of_ae (ae_all_iff.2 hall), hae_int] with t ht htint
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds htint)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - δ < t by linarith)
  obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + δ by linarith)
  have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := fun x hx =>
    interior_subset (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2]))
  exact ht (q₁, q₂) hsub ⟨hq₁_hi.le, hq₂_lo.le⟩

/-- **AGS Remark 1.1.3 ((1.1.5)) in an arbitrary real Hilbert space `H`:**
`u ∈ AC^p(I; H)` iff `u` is a.e. differentiable on `I`, `u' ∈ L^p(I; H)`, and
`u(b) - u(a) = ∫_a^b u'(t) dt` for all `a ≤ b` in `I`. -/
theorem isACp_iff_ae_differentiableAt_memLp_integral_hilbert {p : ℝ≥0∞} {I : Set ℝ} {u : ℝ → H}
    (hI : I.OrdConnected) (hp : 1 ≤ p) :
    IsACp p u I ↔ (∀ᵐ t ∂volume.restrict I, DifferentiableAt ℝ u t) ∧
      MemLp (deriv u) p (volume.restrict I) ∧
      ∀ a ∈ I, ∀ b ∈ I, a ≤ b → u b - u a = ∫ t in a..b, deriv u t := by
  constructor
  · intro hv
    have hd := hv.ae_differentiableAt_hilbert hp hI
    exact ⟨hd, hv.memLp_deriv_of_ae_differentiable hI hp hd, fun _ ha _ hb _ =>
      hv.sub_eq_integral_deriv_of_ae_differentiable hI hp hd ha hb⟩
  · rintro ⟨_, hm, hFTC⟩
    refine ⟨_, hm.norm, fun a ha b hb hab => ?_⟩
    rw [dist_comm, dist_eq_norm, hFTC a ha b hb hab]
    exact intervalIntegral.norm_integral_le_integral_norm hab

/-- **AGS (1.1.6) in an arbitrary real Hilbert space `H`:** `|u'|(t) = ‖u'(t)‖` a.e. on `I`. -/
theorem IsACp.ae_metricDeriv_eq_norm_deriv_hilbert {p : ℝ≥0∞} {I : Set ℝ} {u : ℝ → H}
    (hI : I.OrdConnected) (hp : 1 ≤ p) (hv : IsACp p u I) :
    ∀ᵐ t ∂volume.restrict I, metricDeriv u t = ENNReal.ofReal ‖deriv u t‖ :=
  (hv.ae_differentiableAt_hilbert hp hI).mono fun _ ht => metricDeriv_eq_of_hasDerivAt ht.hasDerivAt

/-- On an arbitrary real Hilbert space `H`, any curve which is `AC^p` on every `[0, T]` is a.e.
differentiable on `(0, ∞)`. -/
theorem IsACp.ae_differentiableAt_Ioi_hilbert {p : ℝ≥0∞} (hp1 : 1 ≤ p) {u : ℝ → H}
    (hac : ∀ T : ℝ, IsACp p u (Icc 0 T)) :
    ∀ᵐ t, t ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ u t := by
  have hall : ∀ n : ℕ, ∀ᵐ t, t ∈ Icc (0 : ℝ) ((n + 1 : ℕ) : ℝ) → DifferentiableAt ℝ u t := fun n =>
    (ae_restrict_iff' measurableSet_Icc).1 ((hac (n + 1 : ℕ)).ae_differentiableAt_hilbert hp1 ordConnected_Icc)
  filter_upwards [ae_all_iff.2 hall] with t ht htpos
  obtain ⟨n, hn⟩ := exists_nat_gt t
  exact ht n ⟨htpos.le, by push_cast; linarith⟩

/-- **AGS Corollary 1.4.2 (unconditional gradient flows in arbitrary real Hilbert spaces):**
in any real Hilbert space `H` (with no separability, finite-dimensionality, or a.e.-differentiability
assumption), every 2-curve of maximal slope `u` with respect to `‖∂°φ‖` on an open set `I` solves
`u'(t) = -∂°φ(u(t))` a.e. on `I`. -/
theorem IsCurveOfMaximalSlope.hilbert_gradient_flow_unconditional {φ : H → EReal} {u : ℝ → H}
    {I : Set ℝ} (hIo : IsOpen I) (hnb : NeverBot φ)
    (hu : IsCurveOfMaximalSlope 2 φ (fun x => (subdiffNorm φ x).toENNReal) u I) :
    ∀ᵐ t, t ∈ I → (minimalSection φ (u t)).Nonempty ∧
      ∀ ξ ∈ minimalSection φ (u t),
        deriv u t = -(InnerProductSpace.toDual ℝ H).symm ξ := by
  have hdu : ∀ᵐ t, t ∈ I → DifferentiableAt ℝ u t := by
    have hall : ∀ q : ℚ × ℚ, ∀ᵐ t, Icc (q.1 : ℝ) (q.2 : ℝ) ⊆ I →
        t ∈ Icc (q.1 : ℝ) (q.2 : ℝ) → DifferentiableAt ℝ u t := by
      rintro ⟨q₁, q₂⟩
      by_cases hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I
      · by_cases hle : (q₁ : ℝ) ≤ (q₂ : ℝ)
        · have hac : IsACp 1 u (Icc (q₁ : ℝ) (q₂ : ℝ)) :=
            hu.1 (hsub (left_mem_Icc.2 hle)) (hsub (right_mem_Icc.2 hle))
          have hdiff := (ae_restrict_iff' measurableSet_Icc).1 hac.ae_differentiableAt_Icc_hilbert
          filter_upwards [hdiff] with t ht _ htIcc using ht htIcc
        · filter_upwards with t _ htIcc
          exact absurd (htIcc.1.trans htIcc.2) hle
      · filter_upwards with t hsub'
        exact absurd hsub' hsub
    filter_upwards [ae_all_iff.2 hall] with t ht htI
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hIo.mem_nhds htI)
    obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show t - δ < t by linarith)
    obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_rat_btwn (show t < t + δ by linarith)
    have hsub : Icc (q₁ : ℝ) (q₂ : ℝ) ⊆ I := fun x hx =>
      hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2])
    exact ht (q₁, q₂) hsub ⟨hq₁_hi.le, hq₂_lo.le⟩
  exact hu.hilbert_gradient_flow hIo hnb hdu

end HilbertAC

end GradientFlows
