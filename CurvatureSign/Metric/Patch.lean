module

/- Part of the formalisation of the CurvatureSign project: generation of the EVI flow on one patch
   from the split comparison.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import CurvatureSign.Metric.PatchBounds

/-!
# Generation on one patch

Paper: Theorem `t:patch`.

Let `ψ : X → (-∞, ∞]` be lower semicontinuous on a complete metric space and `λ`-convex in the
sense of `MSConvex` (the endpoint inequality along one geodesic between any two points of
`dom ψ`), with `dom ψ` inside a set `K` of diameter at most `D` on which the split
comparison (S)+(M) holds, and suppose that exact steps exist from every point of `dom ψ` for all
small `τ`. Then `ψ` generates an `EVI_λ` flow on `closure (dom ψ)`, and every `EVI_λ` solution
starting in `closure (dom ψ)` is a trajectory of this flow (`t_patch`). Write `ℓ = -min{λ, 0}`.

* `uniformCauchySeqOn_pcInterp`: for exact schemes from a point `x₀` of finite slope with steps
  `τ_i → 0`, the piecewise-constant interpolants are uniformly Cauchy on every `[0,T]`, by the
  two-grid estimate `pair_bound`.
* `limit_on_horizon`: their limit satisfies the integrated `EVI_{-ℓ}` on `[0,T]`
  (`limit_evi`, applied to the schemes with `M_T τ_i ≤ r₀`).
* `exists_solution_of_schemes`: the limit is an `EVI_{-ℓ}` solution starting at `x₀`; it is
  Lipschitz on every `[0,T]`.
* `exists_solution_of_slope_lt_top`: from every point of finite slope starts an `EVI_λ`
  solution (Corollary 3.12 of Muratori–Savaré upgrades `EVI_{-ℓ}` to `EVI_λ`).
* `t_patch`: points of finite slope are dense in `dom ψ`, because one exact step from `y` has
  finite slope and lies within `√(2τ(ψ(y) - inf ψ))` of `y`. Corollary 3.8 of Muratori–Savaré
  gives the flow, and uniqueness of `EVI_λ` solutions gives the last claim.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows

variable {X : Type*} [MetricSpace X]

/-- `patchErr` tends to `0` with `τ`. -/
theorem patchErr_tendsto {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ : ℝ} {ω : ℝ → ℝ}
    (hs : SplitComparison K A r₀ C Λ ω) {ℓ M T : ℝ} (hM : 0 < M) :
    Tendsto (fun τ => patchErr C ω ℓ M T τ) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsq : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
    have := Real.continuous_sqrt.tendsto 0
    rw [Real.sqrt_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hMτ : Tendsto (fun τ => M * τ) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2
      ⟨?_, eventually_nhdsWithin_of_forall fun τ hτ => mul_pos hM hτ⟩
    simpa using hid.const_mul M
  have hω := hs.ω_lim.comp hMτ
  have key := (((((hsq.const_mul M).mul_const (Real.sqrt (T + 4))).mul_const
      (Real.sqrt (1 + 2 * ℓ * (T + 4)))).add
      ((hid.const_mul (2 * M ^ 2)).mul_const (T + 4))).const_mul C).add
      (hω.const_mul (M * (T + 4)))
  simp only [mul_zero, zero_mul, add_zero] at key
  exact key

section Solution

variable {ψ : X → EReal} {lam : ℝ} {K : Set X} {A : X → X → X → ℝ} {r₀ C Λ D : ℝ}
  {ω : ℝ → ℝ}

/-- **The interpolants are uniformly Cauchy on `[0,T]`.** Exact schemes from a point `x₀` of
finite slope with steps `τ_i → 0` (`τ_i ≤ 1`, `ℓτ_i ≤ ½`): by `pair_bound` with
`h = √(max(τ_i, τ_j))`. -/
theorem uniformCauchySeqOn_pcInterp (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hs : SplitComparison K A r₀ C Λ ω)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ}
    (hτpos : ∀ i, 0 < τ i) (hτ0 : Tendsto τ atTop (𝓝 0)) {U : ℕ → ℕ → X}
    (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) {T : ℝ} (hT : 0 ≤ T) :
    UniformCauchySeqOn (fun i => pcInterp (τ i) (U i)) atTop (Icc 0 T) := by
  obtain ⟨K₁, K₂, hpair⟩ := pair_bound hbot hw hK hD hs hx₀ hfin hT
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  clear_value M
  -- the bound tends to `0` with `h`
  have hid : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hMh : Tendsto (fun h : ℝ => M * h ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun h hh =>
      mul_pos hM (pow_pos (mem_Ioi.1 hh) 2)⟩
    simpa using (hid.pow 2).const_mul M
  have hg : Tendsto (fun h => K₁ * h + K₂ * ω (M * h ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have := (hid.const_mul K₁).add ((hs.ω_lim.comp hMh).const_mul K₂)
    simpa using this
  -- the block length of a pair of schemes
  have hδ : Tendsto (fun p : ℕ × ℕ => Real.sqrt (max (τ p.1) (τ p.2))) (atTop ×ˢ atTop)
      (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun p =>
      Real.sqrt_pos.2 (lt_max_of_lt_left (hτpos p.1))⟩
    have h1 : Tendsto (fun p : ℕ × ℕ => max (τ p.1) (τ p.2)) (atTop ×ˢ atTop) (𝓝 0) := by
      simpa using (hτ0.comp tendsto_fst).max (hτ0.comp tendsto_snd)
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rw [Real.sqrt_zero] at this
    exact this
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_uniformity_dist.1 hV
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h ≤ 1 ∧ 4 * ell lam * h ≤ 1 / 2 ∧
      M * h ^ 2 ≤ r₀ ∧ K₁ * h + K₂ * ω (M * h ^ 2) < ε ^ 2 := by
    have c1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
    have c2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ≤ 1 := hid.eventually (ge_mem_nhds one_pos)
    have c3 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 4 * ell lam * h ≤ 1 / 2 :=
      (hid.const_mul (4 * ell lam)).eventually (ge_mem_nhds (by norm_num))
    have c4 : ∀ᶠ h in 𝓝[>] (0 : ℝ), M * h ^ 2 ≤ r₀ :=
      (tendsto_nhdsWithin_iff.1 hMh).1.eventually (ge_mem_nhds hs.r₀_pos)
    have c5 := hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε ^ 2))
    filter_upwards [c1, c2, c3, c4, c5] with h a1 a2 a3 a4 a5 using ⟨a1, a2, a3, a4, a5⟩
  filter_upwards [hδ.eventually hev] with p hp
  intro t ht
  apply hεV
  obtain ⟨h0, h1, h2, h3, h4⟩ := hp
  have hsq : Real.sqrt (max (τ p.1) (τ p.2)) ^ 2 = max (τ p.1) (τ p.2) :=
    Real.sq_sqrt (le_max_of_le_left (hτpos p.1).le)
  have hb := hpair _ (τ p.1) (τ p.2) (hτpos _) (hτpos _) (by rw [hsq]; exact le_max_left _ _)
    (by rw [hsq]; exact le_max_right _ _) h0 h1 h2 (hMdef ▸ h3) (U p.1) (U p.2) (hU _) (hU0 _)
    (hU _) (hU0 _) t ht
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 (hb.trans_lt h4)

/-- **The limit on a horizon.** If the interpolants of exact schemes from a point `x₀` of finite
slope, with steps `τ_i → 0`, `τ_i ≤ 1` and `ℓτ_i ≤ ½`, converge uniformly on `[0,T]` to a curve
`u` continuous on `[0,T]`, then `u` satisfies the conclusions of `limit_evi` on `[0,T]`. -/
theorem limit_on_horizon (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ)
    (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hs : SplitComparison K A r₀ C Λ ω) {x₀ : X} (hx₀ : x₀ ∈ dom ψ)
    (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ} (hτpos : ∀ i, 0 < τ i) (hτ1 : ∀ i, τ i ≤ 1)
    (hτs : ∀ i, ell lam * τ i ≤ 1 / 2) (hτ0 : Tendsto τ atTop (𝓝 0)) {U : ℕ → ℕ → X}
    (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) {T : ℝ} (hT : 0 ≤ T)
    {u : ℝ → X} (hcont : ContinuousOn u (Icc 0 T))
    (hconv : TendstoUniformlyOn (fun i => pcInterp (τ i) (U i)) u atTop (Icc 0 T)) :
    (∀ t ∈ Icc 0 T, u t ∈ dom ψ ∧ ψ (u t) ≤ ψ x₀) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ T →
      IntervalIntegrable (fun r => (ψ (u r)).toReal) MeasureTheory.volume s t) ∧
    ∀ w ∈ dom ψ, ∀ s t, 0 < s → s < t → t ≤ T → EVIInequality ψ (-ell lam) u w s t := by
  set M := stepConst (ell lam) (slopeR ψ x₀) T with hMdef
  have hM : 0 < M := stepConst_pos (slopeR_nonneg ψ x₀) T
  obtain ⟨k, hk⟩ : ∃ k, ∀ i ≥ k, M * τ i ≤ r₀ := by
    have := (hτ0.const_mul M).eventually (ge_mem_nhds (by simpa using hs.r₀_pos : M * 0 < r₀))
    exact eventually_atTop.1 this
  have hdata : ∀ i, ∃ e : ℕ → ℝ, DiscreteEVI ψ (ell lam) (τ (i + k)) ⌈(T + 2) / τ (i + k)⌉₊
      (U (i + k)) e (2 * Λ * (M * τ (i + k))) ∧
      ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ (i + k)⌉₊, e n ≤ patchErr C ω (ell lam) M T (τ (i + k)) :=
    fun i => scheme_discreteEVI hbot hw hK hs hfin hT (hτpos _) (hτ1 _) (hτs _)
      (hk _ (by omega)) (hU _) (hU0 _)
  choose e he hesum using hdata
  have hτk : Tendsto (fun i => τ (i + k)) atTop (𝓝 0) := hτ0.comp (tendsto_add_atTop_nat k)
  have hτk' : Tendsto (fun i => τ (i + k)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hτk, Eventually.of_forall fun i => hτpos _⟩
  have herr : Tendsto (fun i => ∑ n ∈ Finset.Icc 1 ⌈(T + 2) / τ (i + k)⌉₊, e i n
      + 2 * Λ * (M * τ (i + k))) atTop (𝓝 0) := by
    have hb : Tendsto (fun i => patchErr C ω (ell lam) M T (τ (i + k))
        + 2 * Λ * (M * τ (i + k))) atTop (𝓝 0) := by
      have := ((patchErr_tendsto (ℓ := ell lam) (T := T) hs hM).comp hτk').add
        ((hτk.const_mul M).const_mul (2 * Λ))
      simpa using this
    refine squeeze_zero (fun i => ?_) (fun i => ?_) hb
    · exact add_nonneg (Finset.sum_nonneg fun n _ => (he i).e_nonneg n) (he i).beta_nonneg
    · have := hesum i
      linarith
  have hconv' : TendstoUniformlyOn (fun i => pcInterp (τ (i + k)) (U (i + k))) u atTop
      (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
    intro ε hε
    exact (tendsto_add_atTop_nat k).eventually (hconv ε hε)
  exact limit_evi (N := fun i => ⌈(T + 2) / τ (i + k)⌉₊) hlsc
    (patch_lower_bound hbot hw hK hD hx₀ hfin) hτk
    (fun i => by have := le_ceil_div_mul (hτpos (i + k)) (T + 2); linarith) he
    (fun i => hU0 _) herr hcont hconv'

/-- **Step 3 of Theorem `t:patch` and the limit.** Exact schemes from a point `x₀` of finite
slope with steps `τ_i → 0`, `τ_i ≤ 1` and `ℓτ_i ≤ ½` give an `EVI_{-ℓ}` solution starting at
`x₀`: the locally uniform limit of their piecewise-constant interpolants. -/
theorem exists_solution_of_schemes [CompleteSpace X] (hbot : NeverBot ψ)
    (hlsc : LowerSemicontinuous ψ) (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hs : SplitComparison K A r₀ C Λ ω) {x₀ : X}
    (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) {τ : ℕ → ℝ} (hτpos : ∀ i, 0 < τ i)
    (hτ1 : ∀ i, τ i ≤ 1) (hτs : ∀ i, ell lam * τ i ≤ 1 / 2) (hτ0 : Tendsto τ atTop (𝓝 0))
    {U : ℕ → ℕ → X} (hU : ∀ i, IsMMScheme ψ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀) :
    ∃ u : ℝ → X, IsEVISolution ψ (-ell lam) u ∧ StartsAt u x₀ := by
  have : Nonempty X := ⟨x₀⟩
  set F : ℕ → ℝ → X := fun i => pcInterp (τ i) (U i) with hF
  have hUC : ∀ T, 0 ≤ T → UniformCauchySeqOn F atTop (Icc 0 T) := fun T hT =>
    uniformCauchySeqOn_pcInterp hbot hw hK hD hs hx₀ hfin hτpos hτ0 hU hU0 hT
  have hneg : ∀ i, ∀ t ≤ 0, F i t = x₀ := fun i t ht =>
    (pcInterp_of_nonpos (hτpos i) (U i) ht).trans (hU0 i)
  -- the pointwise limit
  have hex : ∀ t, ∃ y, Tendsto (fun i => F i t) atTop (𝓝 y) := by
    intro t
    rcases le_or_gt t 0 with ht | ht
    · refine ⟨x₀, ?_⟩
      simp only [hneg _ t ht]
      exact tendsto_const_nhds
    · exact cauchySeq_tendsto_of_complete ((hUC t ht.le).cauchySeq ⟨ht.le, le_rfl⟩)
  set u : ℝ → X := fun t => limUnder atTop (fun i => F i t) with hu
  have hlim : ∀ t, Tendsto (fun i => F i t) atTop (𝓝 (u t)) := fun t =>
    tendsto_nhds_limUnder (hex t)
  have hu0 : u 0 = x₀ := by
    refine tendsto_nhds_unique (hlim 0) ?_
    simp only [hneg _ 0 le_rfl]
    exact tendsto_const_nhds
  have hconv : ∀ T, 0 ≤ T → TendstoUniformlyOn F u atTop (Icc 0 T) := fun T hT =>
    (hUC T hT).tendstoUniformlyOn_of_tendsto fun t _ => hlim t
  -- the limit is Lipschitz on every `[0,T]`
  have hlip : ∀ T, 0 ≤ T → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, s ≤ t →
      dist (u s) (u t) ≤ stepConst (ell lam) (slopeR ψ x₀) T * (t - s) := by
    intro T hT s hs t ht hst
    have hM := stepConst_pos (ℓ := ell lam) (slopeR_nonneg ψ x₀) T
    have hb : ∀ i, dist (F i s) (F i t)
        ≤ stepConst (ell lam) (slopeR ψ x₀) T * (t - s + τ i) := fun i =>
      pcInterp_dist_le (hτpos i) hM.le
        (scheme_step_le hbot hw hfin hT (hτpos i) (hτ1 i) (hτs i) (hU i) (hU0 i)) hs.1 hst
        ((Nat.ceil_mono (div_le_div_of_nonneg_right (by linarith [ht.2]) (hτpos i).le)).trans
          (Nat.le_succ _))
    have hr : Tendsto (fun i => stepConst (ell lam) (slopeR ψ x₀) T * (t - s + τ i)) atTop
        (𝓝 (stepConst (ell lam) (slopeR ψ x₀) T * (t - s))) := by
      simpa using (hτ0.const_add (t - s)).const_mul (stepConst (ell lam) (slopeR ψ x₀) T)
    exact le_of_tendsto_of_tendsto' ((hlim s).dist (hlim t)) hr hb
  have hcont : ∀ T, 0 ≤ T → ContinuousOn u (Icc 0 T) := by
    intro T hT
    have hM := stepConst_pos (ℓ := ell lam) (slopeR_nonneg ψ x₀) T
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε / stepConst (ell lam) (slopeR ψ x₀) T, div_pos hε hM, fun a ha hab => ?_⟩
    have hd : dist (u a) (u b) ≤ stepConst (ell lam) (slopeR ψ x₀) T * dist a b := by
      rcases le_total a b with h | h
      · have := hlip T hT a ha b hb h
        rw [Real.dist_eq, abs_of_nonpos (by linarith)]
        linarith
      · have := hlip T hT b hb a ha h
        rw [dist_comm (u a), Real.dist_eq, abs_of_nonneg (by linarith)]
        exact this
    calc dist (u a) (u b) ≤ stepConst (ell lam) (slopeR ψ x₀) T * dist a b := hd
      _ < stepConst (ell lam) (slopeR ψ x₀) T * (ε / stepConst (ell lam) (slopeR ψ x₀) T) :=
          mul_lt_mul_of_pos_left hab hM
      _ = ε := by field_simp
  -- the limit on every horizon
  have hL := fun T (hT : 0 ≤ T) =>
    limit_on_horizon hbot hlsc hw hK hD hs hx₀ hfin hτpos hτ1 hτs hτ0 hU hU0 hT (hcont T hT)
      (hconv T hT)
  refine ⟨u, ⟨fun t ht => ((hL t ht.le).1 t ⟨ht.le, le_rfl⟩).1, ?_,
    fun s t hs hst => (hL t (by linarith)).2.1 s t hs.le hst le_rfl,
    fun w hw s t hs hst => (hL t (by linarith)).2.2 w hw s t hs hst le_rfl, subset_rfl⟩, ?_⟩
  · intro t ht
    have ht : 0 < t := ht
    exact ((hcont (t + 1) (by linarith)).continuousAt
      (Icc_mem_nhds ht (by linarith))).continuousWithinAt
  · have h1 := hcont 1 zero_le_one 0 ⟨le_rfl, zero_le_one⟩
    have h2 : ContinuousWithinAt u (Ioi 0) 0 :=
      h1.mono_of_mem_nhdsWithin (mem_of_superset (Ioo_mem_nhdsGT one_pos) Ioo_subset_Icc_self)
    unfold StartsAt
    rw [← hu0]
    exact h2

/-- **Solutions from points of finite slope.** Under the hypotheses of Theorem `t:patch`, an
`EVI_λ` solution starts from every point of `dom ψ` of finite slope. -/
theorem exists_solution_of_slope_lt_top [CompleteSpace X] (hbot : NeverBot ψ)
    (hlsc : LowerSemicontinuous ψ) (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K)
    (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D) (hs : SplitComparison K A r₀ C Λ ω)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ x ∈ dom ψ, ∃ y : X, IsMMStep ψ τ x y)
    {x₀ : X} (hx₀ : x₀ ∈ dom ψ) (hfin : metricSlope ψ x₀ < ⊤) :
    ∃ u : ℝ → X, IsEVISolution ψ lam u ∧ StartsAt u x₀ := by
  obtain ⟨τ₀, hτ₀, hstep⟩ := hsolv
  have hℓ := ell_nonneg lam
  set c := min τ₀ (min 1 (1 / (2 * ell lam + 1))) with hcdef
  have hc : 0 < c := lt_min hτ₀ (lt_min one_pos (by positivity))
  set τ : ℕ → ℝ := fun i => c * (1 / ((i : ℝ) + 1)) with hτdef
  have hτpos : ∀ i, 0 < τ i := fun i => by positivity
  have hτc : ∀ i, τ i ≤ c := fun i =>
    mul_le_of_le_one_right hc.le ((div_le_one (by positivity)).2 (by
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith))
  have hτ₀' : ∀ i, τ i ≤ τ₀ := fun i => (hτc i).trans (min_le_left _ _)
  have hτ1 : ∀ i, τ i ≤ 1 := fun i => (hτc i).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτs : ∀ i, ell lam * τ i ≤ 1 / 2 := fun i => by
    have h1 : τ i ≤ 1 / (2 * ell lam + 1) :=
      (hτc i).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [hτpos i]
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
    rw [mul_zero] at this
    exact this
  have hsch : ∀ i, ∃ V : ℕ → X, V 0 = x₀ ∧ IsMMScheme ψ (τ i) V := fun i =>
    exists_scheme_of_invariant (K := dom ψ) subset_rfl
      (fun y hy y' hy' => hy'.mem_dom (hτpos i) hy)
      (fun y hy => hstep (τ i) (hτpos i) (hτ₀' i) y hy) hx₀
  choose U hU0 hU using hsch
  obtain ⟨u, hu, hst⟩ :=
    exists_solution_of_schemes hbot hlsc hw hK hD hs hx₀ hfin hτpos hτ1 hτs hτ0 hU hU0
  refine ⟨u, ?_, hst⟩
  rcases (neg_ell_le lam).lt_or_eq with hlt | heq
  · exact msCor312 ψ hbot hlsc _ _ hlt hw u hu
  · rw [← heq]
    exact hu

/-- **Density of the points of finite slope.** Under the hypotheses of Theorem `t:patch`, every
point of `dom ψ` is a limit of points of `dom ψ` of finite slope: an exact step `y_τ` from `y`
has finite slope and `d²(y, y_τ) ≤ 2τ(ψ(y) - inf ψ)`. -/
theorem dom_subset_closure_slope_lt_top (hbot : NeverBot ψ) (hw : MSConvex ψ lam)
    (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ x ∈ dom ψ, ∃ y : X, IsMMStep ψ τ x y) :
    dom ψ ⊆ closure {x | x ∈ dom ψ ∧ metricSlope ψ x < ⊤} := by
  obtain ⟨τ₀, hτ₀, hstep⟩ := hsolv
  intro y hy
  -- a step lands at a point of finite slope
  have hreg : ∀ τ : ℝ, 0 < τ → ∀ y' : X, IsMMStep ψ τ y y' →
      y' ∈ dom ψ ∧ metricSlope ψ y' < ⊤ := fun τ hτ y' hy' =>
    ⟨hy'.mem_dom hτ hy, lt_of_le_of_lt (cp_euler_slope_step hbot hτ hy' hy) (EReal.coe_lt_top _)⟩
  -- a lower bound
  obtain ⟨y₁, hy₁⟩ := hstep τ₀ hτ₀ le_rfl y hy
  have hr₁ := hreg τ₀ hτ₀ y₁ hy₁
  set m := (ψ y₁).toReal - slopeR ψ y₁ * D - ell lam / 2 * D ^ 2
  have hm : ∀ z ∈ dom ψ, m ≤ (ψ z).toReal := fun z hz =>
    patch_lower_bound_toReal hbot hw hK hD hr₁.1 hr₁.2 hz
  set a := (ψ y).toReal - m
  have ha : 0 ≤ a := by have := hm y hy; simp only [a]; linarith
  rw [Metric.mem_closure_iff]
  intro ε hε
  set τ := min τ₀ (ε ^ 2 / (4 * (a + 1))) with hτdef
  have hτ : 0 < τ := lt_min hτ₀ (by positivity)
  obtain ⟨y', hy'⟩ := hstep τ hτ (min_le_left _ _) y hy
  have hr := hreg τ hτ y' hy'
  refine ⟨y', hr, ?_⟩
  have hd := hy'.dist_sq_le hτ hy (hbot y')
  have hmy := hm y' hr.1
  have hτε : τ * (4 * (a + 1)) ≤ ε ^ 2 := by
    have := min_le_right τ₀ (ε ^ 2 / (4 * (a + 1)))
    rw [← hτdef, le_div_iff₀ (by positivity)] at this
    exact this
  have h2 : dist y y' ^ 2 < ε ^ 2 := by
    have h3 : dist y y' ^ 2 ≤ 2 * τ * a := by
      have : (ψ y).toReal - (ψ y').toReal ≤ a := by simp only [a]; linarith
      exact hd.trans (mul_le_mul_of_nonneg_left this (by positivity))
    nlinarith
  exact (pow_lt_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 h2

/-- **Theorem `t:patch`, generation on one patch.** Let `ψ : X → (-∞, ∞]` be lower
semicontinuous on a complete metric space and `λ`-convex in the sense of Muratori–Savaré
(`MSConvex`: the endpoint inequality along one geodesic between any two points of `dom ψ`).
Suppose that `dom ψ` lies in a set `K` of diameter at most `D` on which the split comparison
(S)+(M) holds, and that exact steps exist from every point of `dom ψ` for all `τ ≤ τ₀`. Then
there is an `EVI_λ` flow `S` of `ψ` on `closure (dom ψ)`, and every `EVI_λ` solution starting at
a point `x` of `closure (dom ψ)` is `t ↦ S t x`. -/
theorem t_patch [CompleteSpace X] (hbot : NeverBot ψ) (hlsc : LowerSemicontinuous ψ)
    (hw : MSConvex ψ lam) (hK : dom ψ ⊆ K) (hD : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ D)
    (hs : SplitComparison K A r₀ C Λ ω)
    (hsolv : ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∀ x ∈ dom ψ, ∃ y : X, IsMMStep ψ τ x y) :
    ∃ S : ℝ → X → X, IsEVIFlow ψ lam (closure (dom ψ)) S ∧
      ∀ x ∈ closure (dom ψ), ∀ u : ℝ → X, IsEVISolution ψ lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x := by
  set D₀ : Set X := {x | x ∈ dom ψ ∧ metricSlope ψ x < ⊤} with hD₀
  have hsol : ∀ x ∈ D₀, ∃ u : ℝ → X, IsEVISolution ψ lam u ∧ StartsAt u x := fun x hx =>
    exists_solution_of_slope_lt_top hbot hlsc hw hK hD hs hsolv hx.1 hx.2
  have hsub : D₀ ⊆ closure (dom ψ) := fun x hx => subset_closure hx.1
  have hcomplete : ∀ c : ℝ, IsComplete (sublevel ψ c) := fun c =>
    (hlsc.isClosed_preimage (c : EReal)).isComplete
  obtain ⟨S, hS⟩ := msCor38 ψ lam hbot D₀ hsub hcomplete hsol
  have hclos : closure (trajSet ψ lam D₀) = closure (dom ψ) := by
    apply Subset.antisymm
    · apply closure_mono
      rintro y (hy | ⟨x, -, u, hu, -, t, ht, rfl⟩)
      · exact hy.1
      · exact hu.mem_dom t ht
    · apply closure_minimal _ isClosed_closure
      exact (dom_subset_closure_slope_lt_top hbot hw hK hD hsolv).trans
        (closure_mono subset_union_left)
  rw [hclos] at hS
  refine ⟨S, hS, ?_⟩
  intro x hx u hu hst t ht
  exact msUnique ψ lam u (fun t => S t x) x hu (hS.solution x hx) hst (hS.startsAt x hx) t ht

end Solution

end CurvatureSign
