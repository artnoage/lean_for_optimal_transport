# Chapter 7

### `AGS-7.1.0` — (7.1.1), (7.1.3): the Wasserstein distance and optimal plans

pp. 151–152, (7.1.1), (7.1.3).

`W_p(μ, ν)^p = min {∫ d(x, y)^p dγ : γ ∈ Γ(μ, ν)}`, attained; `Γ_o(μ, ν)` is the set of minimisers,
convex and narrowly compact. `W_p` is a metric on `P_p(X)`. The triangle inequality comes from
gluing two optimal plans (Remark 5.3.3) and the triangle inequality in `L^p`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.15`, `AGS-5.3.2`, `AGS-6.0.0`

- [`GradientFlows.distPowCost`](../../GradientFlows/Ch7/Wasserstein.lean#L41)
- [`GradientFlows.wassersteinPow`](../../GradientFlows/Ch7/Wasserstein.lean#L73)
- [`GradientFlows.wasserstein`](../../GradientFlows/Ch7/Wasserstein.lean#L77)
- [`GradientFlows.wasserstein_triangle`](../../GradientFlows/Ch7/Wasserstein.lean#L116)
- [`GradientFlows.eq_of_wasserstein_eq_zero`](../../GradientFlows/Ch7/Wasserstein.lean#L186)
- [`GradientFlows.wassersteinPow_ne_top`](../../GradientFlows/Ch7/Wasserstein.lean#L209)
- [`GradientFlows.Wasserstein`](../../GradientFlows/Ch7/Wasserstein.lean#L338)
- `GradientFlows.Wasserstein.instMetricSpace`
- [`GradientFlows.mixProb_mem_optimalPlans`](../../GradientFlows/Ch7/Wasserstein.lean#L310)
- [`GradientFlows.isCompact_optimalPlans`](../../GradientFlows/Ch7/Wasserstein.lean#L268)

### `AGS-7.1.0a` — (7.1.4)–(7.1.6): transport maps and the push-forward bound

p. 152, (7.1.4)–(7.1.6).

The notation `t_μ^ν` for a unique optimal plan induced by a map, (7.1.5), and the bound
`W_p(r_# μ, s_# μ) ≤ ‖d(r, s)‖_{L^p(μ)}` for Borel `r, s` (7.1.6).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0`

- [`GradientFlows.wassersteinPow_eq_of_graphPlan`](../../GradientFlows/Ch7/Wasserstein.lean#L261)
- [`GradientFlows.wasserstein_map_le`](../../GradientFlows/Ch7/Wasserstein.lean#L250)

### `AGS-7.1.0b` — (7.1.2): Kantorovich–Rubinstein duality for `p = 1`

p. 152, (7.1.2).

For `μ, ν` with bounded supports, `W_1(μ, ν) = sup {∫ ϕ d(μ − ν) : ϕ 1-Lipschitz}`. The proof uses the
duality (6.1.1) and the fact that, for `c = d`, c-concave functions are the 1-Lipschitz ones and
`ϕ^c = −ϕ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.1.1`, `AGS-6.1.2`, `AGS-7.1.0`

- [`GradientFlows.wassersteinPow_one_eq_iSup`](../../GradientFlows/Ch7/KantorovichRubinstein.lean#L131)
- [`GradientFlows.isLUB_wasserstein_one`](../../GradientFlows/Ch7/KantorovichRubinstein.lean#L165)

### `AGS-7.1.0c` — (7.1.7): optimality is `d^p`-monotonicity of the support

pp. 152–153, (7.1.7).

`γ ∈ Γ_o(μ, ν)` iff `supp γ` is `d^p`-monotone (Definition 6.1.3), for `μ, ν ∈ P_p(X)`. The cost
is continuous, so c-monotonicity of a concentration set passes to the support.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.1.4`, `AGS-7.1.0`

- [`GradientFlows.mem_optimalPlans_iff_cMonotone_support`](../../GradientFlows/Ch7/Optimality.lean#L77)

### `AGS-7.1.1` — Remark 7.1.1: the union of optimal supports is monotone (7.1.8)

p. 153, Remark 7.1.1, (7.1.8).

`⋃ {supp γ : γ ∈ Γ_o(μ, ν)}` is `d^p`-monotone. Proof: a narrowly dense sequence `(γₙ)` in `Γ_o` and the
optimal plan `Σ 2^{−n} γₙ`, whose support is the closure of the union.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0c`

- [`GradientFlows.cMonotone_closure_iUnion_support`](../../GradientFlows/Ch7/Optimality.lean#L149)

### `AGS-7.1.2` — Remark 7.1.2: cyclical monotonicity when `p = 2`, `X` Hilbert

p. 153, Remark 7.1.2, (7.1.9).

(7.1.7) for `p = 2` is cyclical monotonicity (7.1.9). If `r = ∇φ` with `φ` convex and `C¹`, then `r` is an
optimal map for every `μ ∈ P_2(X)` with `∫ |r|² dμ < ∞`. Mostly in `Quadratic.lean`
(`cMonotone_quadCost_iff`, `mem_optimalPlans_of_fenchel`); the second sentence also holds for pre-Hilbert `X`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.2.13`, `AGS-7.1.0c`

- [`GradientFlows.cMonotone_distPowCost_two_iff`](../../GradientFlows/Ch7/Optimality.lean#L182)
- [`GradientFlows.graphPlan_mem_optimalPlans_of_subgradient`](../../GradientFlows/Ch7/Optimality.lean#L199)

### `AGS-7.1.3` — Proposition 7.1.3: stability of optimality, narrow l.s.c. (7.1.10)

p. 153, Proposition 7.1.3, (7.1.10).

If `μₙ¹ → μ¹`, `μₙ² → μ²` narrowly and `γₙ ∈ Γ_o(μₙ¹, μₙ²)` have bounded cost, then `(γₙ)` is narrowly
relatively compact, its limit points are optimal, and `W_p(μ¹, μ²) ≤ liminf W_p(μₙ¹, μₙ²)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.15`, `AGS-5.1.8`, `AGS-5.2.2`, `AGS-7.1.0c`

**Errata** · `err:ch7-wasserstein-power`

- [`GradientFlows.wasserstein_optimalPlans_stability`](../../GradientFlows/Ch7/WassersteinStability.lean#L48)
- [`GradientFlows.lowerSemicontinuous_wasserstein`](../../GradientFlows/Ch7/WassersteinStability.lean#L31)
- [`GradientFlows.mem_optimalPlans_of_cMonotone_continuous`](../../GradientFlows/Ch7/ClippedPotentials.lean#L97)

### `AGS-7.1.4` — Lemma 7.1.4: weak narrow l.s.c. of `W_p` in Hilbert spaces (7.1.11)

p. 154, Lemma 7.1.4, (7.1.11).

For weakly tight sequences (5.1.32) converging narrowly in `P(X_w)`, `W_p` is l.s.c.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.12`, `AGS-7.1.3`

- [`GradientFlows.WeakNormData.wasserstein_le_liminf_weak`](../../GradientFlows/Ch7/WeakTransportCost.lean#L103)
- [`GradientFlows.kantorovichCost_map_measurableEquiv`](../../GradientFlows/Ch7/WeakTransportCost.lean#L54)
- [`GradientFlows.WeakNormData.radonSpace_weakNorm`](../../GradientFlows/Ch7/WeakTransportCost.lean#L72)

### `AGS-7.1.5` — Proposition 7.1.5: separability, completeness, compactness (7.1.12)

pp. 154–155, Proposition 7.1.5, (7.1.12).

`(P_p(X), W_p)` is a separable metric space, complete if `X` is complete. `K` is relatively compact iff
it is tight with uniformly integrable `p`-moments. `W_p(μₙ, μ) → 0` iff `μₙ → μ` narrowly with uniformly
integrable `p`-moments.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.7`, `AGS-5.2.2`, `AGS-5.3.4`, `AGS-7.1.0a`, `AGS-7.1.3`

**Errata** · `err:ch7-compact-tight`

- [`GradientFlows.Wasserstein.tendsto_iff_narrow_unifIntegrable`](../../GradientFlows/Ch7/WassersteinConvergence.lean#L116)
- [`GradientFlows.Wasserstein.tendsto_iff_narrow_lintegral`](../../GradientFlows/Ch7/WassersteinCompactness.lean#L42)
- [`GradientFlows.Wasserstein.isEmbedding_probabilityMeasure_moment`](../../GradientFlows/Ch7/WassersteinCompactness.lean#L59)
- [`GradientFlows.Wasserstein.instCompleteSpace`](../../GradientFlows/Ch7/WassersteinCompleteness.lean#L41)
- [`GradientFlows.Wasserstein.isCompact_closure_iff_narrow_unifIntegrable`](../../GradientFlows/Ch7/WassersteinCompactness.lean#L101)
- [`GradientFlows.Wasserstein.isCompact_closure_iff_tight_unifIntegrable`](../../GradientFlows/Ch7/WassersteinCompactness.lean#L131)

### `AGS-7.1.6` — Remark 7.1.6: limit of optimal plans (7.1.13)

p. 155, Remark 7.1.6, (7.1.13).

If `μₙ → μ` in `P_p(X)` and `γₙ ∈ Γ_o(μ, μₙ)`, then `γₙ → (i × i)_# μ` in `P_p(X × X)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.5`

- [`GradientFlows.tendsto_optimalPlans_diagonal`](../../GradientFlows/Ch7/DiagonalPlans.lean#L75)
- [`GradientFlows.wasserstein_diagonal_le_of_optimal`](../../GradientFlows/Ch7/DiagonalPlans.lean#L68)
- [`GradientFlows.hasFiniteMoment_transportPlan`](../../GradientFlows/Ch7/DiagonalPlans.lean#L24)

### `AGS-7.1.7` — Remark 7.1.7: `P(X)` is Polish if `X` is Polish

p. 156, Remark 7.1.7.

Narrow convergence is metrisable (Remark 5.1.1), and `P(X)` is Polish when `X` is: `W_p` for a bounded
equivalent metric. Check Mathlib first (Lévy–Prokhorov).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.5`

- [`GradientFlows.polishSpace_probabilityMeasure`](../../GradientFlows/Ch7/PolishProbability.lean#L81)
- [`GradientFlows.wassersteinHomeomorphProbabilityMeasure`](../../GradientFlows/Ch7/PolishProbability.lean#L61)

### `AGS-7.1.8` — Remark 7.1.8: bounded sets of `P_p` in infinite-dimensional Hilbert spaces

p. 156, Remark 7.1.8.

Bounded subsets of `P_p(X)` are not relatively compact in `P(X)`, but they are in `P(X_w)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.12`, `AGS-7.1.5`

- [`GradientFlows.WeakNormData.isCompact_closure_of_wasserstein_isBounded`](../../GradientFlows/Ch7/HilbertBounded.lean#L42)
- [`GradientFlows.exists_wasserstein_isBounded_not_isCompact_closure`](../../GradientFlows/Ch7/HilbertBounded.lean#L60)

### `AGS-7.1.9` — Remark 7.1.9: `P_p(X)` is locally compact only if `X` is compact

p. 156, Remark 7.1.9.

The closed `W_p`-ball of radius `ε` around `δ_{x₀}` is not compact unless `X` is. Witnesses:
`(1 − mₙ)δ_{x₀} + mₙ δ_{xₙ}`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.8`, `AGS-7.1.5`

- [`GradientFlows.Wasserstein.compactSpace_of_isCompact_closedBall_dirac`](../../GradientFlows/Ch7/LocalCompactness.lean#L99)
- [`GradientFlows.Wasserstein.compactSpace_of_weaklyLocallyCompactSpace`](../../GradientFlows/Ch7/LocalCompactness.lean#L132)

### `AGS-7.1.10` — Lemma 7.1.10: approximation by convolution (7.1.14)–(7.1.15)

p. 156, Lemma 7.1.10.

For `μ ∈ P_p(ℝᵈ)` and mollifiers `ρ_ε` with finite `p`-moment, `W_p(μ, μ ∗ ρ_ε) ≤ ε m_p(ρ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0a`

- [`GradientFlows.convProb`](../../GradientFlows/Ch7/Convolution.lean#L46)
- [`GradientFlows.wasserstein_conv_le`](../../GradientFlows/Ch7/Convolution.lean#L57)
- [`GradientFlows.hasFiniteMoment_conv`](../../GradientFlows/Ch7/Convolution.lean#L88)
- [`GradientFlows.convWasserstein`](../../GradientFlows/Ch7/Convolution.lean#L125)
- [`GradientFlows.mollifier`](../../GradientFlows/Ch7/Convolution.lean#L140)
- [`GradientFlows.mollifierMeasure`](../../GradientFlows/Ch7/Convolution.lean#L144)
- [`GradientFlows.mollifierMeasure_eq_map_smul`](../../GradientFlows/Ch7/Convolution.lean#L148)
- [`GradientFlows.isProbabilityMeasure_mollifierMeasure`](../../GradientFlows/Ch7/Convolution.lean#L190)
- [`GradientFlows.mollifierProb`](../../GradientFlows/Ch7/Convolution.lean#L200)
- [`GradientFlows.convProb_mollifier_eq_withDensity`](../../GradientFlows/Ch7/Convolution.lean#L207)
- [`GradientFlows.lintegral_edist_rpow_mollifierMeasure`](../../GradientFlows/Ch7/Convolution.lean#L248)
- [`GradientFlows.hasFiniteMoment_mollifierMeasure`](../../GradientFlows/Ch7/Convolution.lean#L271)
- [`GradientFlows.wasserstein_conv_mollifier_le`](../../GradientFlows/Ch7/Convolution.lean#L282)
- [`GradientFlows.dist_conv_mollifier_le`](../../GradientFlows/Ch7/Convolution.lean#L296)
- [`GradientFlows.tendsto_conv_mollifier`](../../GradientFlows/Ch7/Convolution.lean#L320)

### `AGS-7.1.11` — Remark 7.1.11: `W_p` convergence in Hilbert spaces (7.1.16)

pp. 157–158, Remark 7.1.11, (7.1.16)–(7.1.18).

`W_p(μₙ, μ) → 0` iff `μₙ → μ` narrowly in `P(X_w)` and `∫ |x|^p dμₙ → ∫ |x|^p dμ`. The book's second proof
uses Lemma 10.2.1 (a forward reference: `c_p |x₁ − x₂|^p ≤ |x₂|^p/p − |x₁|^p/p − ⟨j_p(x₁), x₂ − x₁⟩`) and
Lemma 5.2.4; the first uses Proposition 5.1.13.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.13`, `AGS-5.2.4`, `AGS-7.1.5`, `AGS-7.1.6`

- [`GradientFlows.WeakNormData.tendsto_wasserstein_iff_weak_and_integral`](../../GradientFlows/Ch7/HilbertConvergence.lean#L62)
- [`GradientFlows.WeakNormData.tendsto_wasserstein_iff_weak_and_lintegral`](../../GradientFlows/Ch7/HilbertConvergence.lean#L120)
- [`GradientFlows.WeakNormData.tendsto_wasserstein_zero_iff_weak_and_integral`](../../GradientFlows/Ch7/HilbertConvergence.lean#L148)

### `AGS-7.2.0` — (7.2.1)–(7.2.5): constant-speed geodesics and interpolating plans

p. 158, (7.2.1)–(7.2.5).

Constant-speed geodesics in `P_p(X)` (7.2.1), i.e. `IsGeodesicBetween` for the `W_p` metric, and the
interpolations `π_t^{i→j} = (1 − t)πⁱ + tπʲ`, with `μ_t^{i→j} = (π_t^{i→j})_# μ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0`

- [`GradientFlows.interpMap`](../../GradientFlows/Ch7/Geodesics.lean#L46)
- [`GradientFlows.interpPlanLeft`](../../GradientFlows/Ch7/Geodesics.lean#L49)
- [`GradientFlows.interpPlanRight`](../../GradientFlows/Ch7/Geodesics.lean#L52)
- [`GradientFlows.interpCoord`](../../GradientFlows/Ch7/Geodesics.lean#L55)
- [`GradientFlows.interpCoordPair`](../../GradientFlows/Ch7/Geodesics.lean#L60)
- [`GradientFlows.interpMeasure`](../../GradientFlows/Ch7/Geodesics.lean#L118)
- [`GradientFlows.interpMeasureN`](../../GradientFlows/Ch7/Geodesics.lean#L123)
- [`GradientFlows.interpPlanN`](../../GradientFlows/Ch7/Geodesics.lean#L129)
- [`GradientFlows.interpMeasure_zero`](../../GradientFlows/Ch7/Geodesics.lean#L134)
- [`GradientFlows.interpMeasure_one`](../../GradientFlows/Ch7/Geodesics.lean#L143)
- [`GradientFlows.hasFiniteMoment_interpMeasure`](../../GradientFlows/Ch7/Geodesics.lean#L152)
- [`GradientFlows.interpWasserstein`](../../GradientFlows/Ch7/Geodesics.lean#L199)

### `AGS-7.2.1` — Lemma 7.2.1: plans from an interior point of a geodesic

pp. 158–159, Lemma 7.2.1, (7.2.6).

For `0 < t < 1`, `Γ_o(μ_t, μ₁)` and `Γ_o(μ₀, μ_t)` each contain exactly one plan, induced by a map. The
composition `μ = μ_{t1} ∘ μ_{0t}` is optimal, and (7.2.6) holds. The proof uses strict convexity of the
`L^p` norm (`p > 1`) and barycentres of the disintegration.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.3.1`, `AGS-5.3.2`, `AGS-7.2.0`

- [`GradientFlows.geodesic_interior_optimalPlans`](../../GradientFlows/Ch7/Geodesics.lean#L887)
- [`GradientFlows.geodesic_interior_composePlans`](../../GradientFlows/Ch7/Geodesics.lean#L913)

### `AGS-7.2.2` — Theorem 7.2.2: characterisation of constant-speed geodesics

p. 159, Theorem 7.2.2, (7.2.7).

For `μ ∈ Γ_o(μ¹, μ²)`, `t ↦ μ_t^{1→2}` is a constant-speed geodesic. Conversely, every constant-speed
geodesic has this form for some optimal `μ`, built from any interior point as in Lemma 7.2.1. In
particular `P_p(X)` is a geodesic space.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0a`, `AGS-7.2.1`

- [`GradientFlows.wasserstein_interpMeasure_le`](../../GradientFlows/Ch7/Geodesics.lean#L215)
- [`GradientFlows.isGeodesicBetween_interpWasserstein`](../../GradientFlows/Ch7/Geodesics.lean#L242)
- [`GradientFlows.exists_optimalPlan_eq_interp_of_isGeodesic`](../../GradientFlows/Ch7/Geodesics.lean#L938)
- [`GradientFlows.isGeodesicBetween_iff_exists_optimalPlan`](../../GradientFlows/Ch7/Geodesics.lean#L1021)

### `AGS-7.2.3` — (7.2.8): geodesics on the line

p. 160, (7.2.8).

On `X = ℝ`, the quantile functions interpolate linearly: `F⁻¹_{μ_t} = (1 − t)F⁻¹_{μ¹} + tF⁻¹_{μ²}` a.e.
on `(0, 1)`. Uses the quantile representation of Theorem 6.0.2.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.0.2`, `AGS-7.2.2`

- [`GradientFlows.eq_quantilePlan_of_mem_optimalPlans_distPowCost`](../../GradientFlows/Ch7/Geodesics.lean#L1072)
- [`GradientFlows.quantile_map_quantileLevels_ae`](../../GradientFlows/Ch7/Geodesics.lean#L1094)
- [`GradientFlows.quantile_interpMeasure_ae`](../../GradientFlows/Ch7/Geodesics.lean#L1173)

### `AGS-7.3.0` — (7.3.2)–(7.3.7): `W_μ` along a plan, and its identities

pp. 160–161, (7.3.2)–(7.3.7).

`W_μ²(μ_t^{i→j}, μᵏ) = ∫ |(1 − t)xᵢ + txⱼ − xₖ|² dμ` for `μ ∈ Γ(μ¹, μ², μ³)`. It bounds `W_2²` (7.3.3) and
satisfies the Hilbertian identity (7.3.4) and the derivative formulas (7.3.5)–(7.3.7).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0a`, `AGS-7.2.0`

- [`GradientFlows.wassersteinPow_two_toReal_le`](../../GradientFlows/Ch7/Curvature.lean#L145)
- [`GradientFlows.integral_norm_interpMap_sub_sq`](../../GradientFlows/Ch7/Curvature.lean#L191)
- [`GradientFlows.hasDerivAt_integral_norm_interpMap_sub_sq`](../../GradientFlows/Ch7/Curvature.lean#L207)
- [`GradientFlows.derivFormula_eq_right`](../../GradientFlows/Ch7/Curvature.lean#L253)
- [`GradientFlows.derivFormula_eq_left`](../../GradientFlows/Ch7/Curvature.lean#L266)

### `AGS-7.3.1` — Proposition 7.3.1: lifting an optimal plan from an interpolated measure

p. 161, Proposition 7.3.1, (7.3.8)–(7.3.10).

Given `μ¹² ∈ Γ(μ¹, μ²)`, `t ∈ (0, 1)` and `μ_t³ ∈ Γ_o(μ_t^{1→2}, μ³)`, there is `μ_t ∈ Γ(μ¹², μ³)` with
`(π_t^{1→2,3})_# μ_t = μ_t³`. It is unique if `μ¹²` is optimal, and (7.3.9) holds.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.3.2`, `AGS-7.2.1`, `AGS-7.3.0`

- [`GradientFlows.exists_plan_lift`](../../GradientFlows/Ch7/Curvature.lean#L310)
- [`GradientFlows.plan_lift_unique`](../../GradientFlows/Ch7/Curvature.lean#L1479)
- [`GradientFlows.wassersteinPow_two_interp_eq_of_lift`](../../GradientFlows/Ch7/Curvature.lean#L393)

### `AGS-7.3.2` — Theorem 7.3.2: `P_2(X)` is positively curved (7.3.11)–(7.3.12)

p. 162, Theorem 7.3.2, (7.3.11)–(7.3.12); Section 12.3.

`W_2²(μ_t^{1→2}, μ³) ≥ (1 − t)W_2²(μ¹, μ³) + tW_2²(μ², μ³) − t(1 − t)W_{μ¹²}²(μ¹, μ²)`, and
`t ↦ W_2²(μ_t^{1→2}, μ³) − t² W_{μ¹²}²(μ¹, μ²)` is concave. With `μ¹²` optimal this is (7.3.12), the
PC-space property. Lean target: also `MetricGeometry.CBB0` for the `W_2` space, if it follows from
(7.3.12) together with the geodesic property; check the comparison definitions first.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.2.2`, `AGS-7.3.1`

- [`GradientFlows.le_wassersteinPow_two_interp`](../../GradientFlows/Ch7/Curvature.lean#L414)
- [`GradientFlows.concaveOn_wassersteinPow_two_interp`](../../GradientFlows/Ch7/Curvature.lean#L463)
- [`GradientFlows.le_wassersteinPow_two_interp_of_optimal`](../../GradientFlows/Ch7/Curvature.lean#L446)
- [`GradientFlows.Wasserstein.cbb0`](../../GradientFlows/Ch7/Curvature.lean#L878)

### `AGS-7.3.3` — Example 7.3.3: the inequality (7.3.1) can be strict

pp. 162–163, Example 7.3.3.

Three two-point measures in `ℝ²` with `W_2²(μ¹, μ²) = 40`, `W_2²(μ¹, μ³) = W_2²(μ², μ³) = 30` and
`W_2²(μ_{1/2}, μ³) = 24 > 30/2 + 30/2 − 40/4`. The geodesic between the first two laws is unique.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.0.1`, `AGS-7.1.2`, `AGS-7.2.1`, `AGS-7.2.2`, `AGS-7.3.2`

- [`GradientFlows.example_7_3_3`](../../GradientFlows/Ch7/CurvatureExample.lean#L122)
- [`GradientFlows.example_7_3_3_unique_geodesic`](../../GradientFlows/Ch7/CurvatureExample.lean#L170)
- [`GradientFlows.twoPoint_mem_optimalPlans`](../../GradientFlows/Ch7/CurvatureExample.lean#L65)
- [`GradientFlows.toReal_wassersteinPow_two_twoPoint`](../../GradientFlows/Ch7/CurvatureExample.lean#L99)

### `AGS-7.3.4` — Corollary 7.3.4: one-sided derivatives along interpolations (7.3.13)–(7.3.14)

pp. 163–164, Corollary 7.3.4.

The one-sided derivatives of `t ↦ W_2²(μ_t^{1→2}, μ³)` exist by semiconcavity, agree off a countable set
(7.3.13), and are bounded through `W_{μ_t}` by (7.3.14), with equality at differentiability points.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.3.1`, `AGS-7.3.2`

- [`GradientFlows.rightDeriv_le_le_leftDeriv_of_lift`](../../GradientFlows/Ch7/Curvature.lean#L625)
- [`GradientFlows.le_of_hasDerivWithinAt_Ioi_of_lift`](../../GradientFlows/Ch7/Curvature.lean#L569)
- [`GradientFlows.ge_of_hasDerivWithinAt_Iio_of_lift`](../../GradientFlows/Ch7/Curvature.lean#L597)
- [`GradientFlows.eq_of_hasDerivAt_of_lift`](../../GradientFlows/Ch7/Curvature.lean#L664)
- [`GradientFlows.countable_rightDeriv_ne_leftDeriv_wassersteinPow_two_interp`](../../GradientFlows/Ch7/Curvature.lean#L682)

### `AGS-7.3.5` — Definition 7.3.5: the class `Γ_o(μ¹², μ³)`

p. 164, Definition 7.3.5.

Three-plans `μ ∈ Γ(μ¹², μ³)` whose `(1, 3)` marginal is optimal.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.0`

- [`GradientFlows.optimalLifts`](../../GradientFlows/Ch7/Curvature.lean#L999)
- [`GradientFlows.mem_optimalLifts_iff`](../../GradientFlows/Ch7/Curvature.lean#L1015)

### `AGS-7.3.6` — Proposition 7.3.6: the right derivative at `t = 0` (7.3.15)–(7.3.17)

pp. 164–165, Proposition 7.3.6.

For `μ ∈ Γ_o(μ¹², μ³)` minimising `∫ |x₂ − x₃|²` (7.3.15),
`d⁺/dt W_2²(μ_t^{1→2}, μ³)|_{t=0} = −2 ∫ ⟨x₂ − x₁, x₃ − x₁⟩ dμ`, which equals the minimum over `Γ_o(μ¹², μ³)`
(7.3.17).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-7.1.3`, `AGS-7.3.4`, `AGS-7.3.5`

- [`GradientFlows.hasDerivWithinAt_wassersteinPow_two_interp_zero`](../../GradientFlows/Ch7/Curvature.lean#L1047)
- [`GradientFlows.sub_sub_eq_neg_two_integral_inner`](../../GradientFlows/Ch7/Curvature.lean#L1268)
- [`GradientFlows.exists_isMinOn_optimalLifts`](../../GradientFlows/Ch7/Curvature.lean#L1295)
- [`GradientFlows.exists_hasDerivWithinAt_wassersteinPow_two_interp_zero`](../../GradientFlows/Ch7/Curvature.lean#L1359)
