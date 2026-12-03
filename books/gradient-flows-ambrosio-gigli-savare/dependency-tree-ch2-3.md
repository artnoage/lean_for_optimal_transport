# Chapters 2–3

### `AGS-2.0.2` — Partitions, the functional `Φ`, resolvents, discrete solutions

pp. 39–42, (2.0.1)–(2.0.9), Definition 2.0.2, Remarks 2.0.3, 2.0.7.

A partition (2.0.1) with nodes `t_n`, steps `τ_n` and mesh `|τ| = sup τ_n`; the functional
`Φ(τ, U; V) = d(U, V)^p / (p τ^{p−1}) + φ(V)` ((2.0.3b), (2.0.12)); the resolvent `J_τ[U]`, the set
of minimisers (2.0.5); a discrete solution `U_τ^n ∈ J_{τ_n}[U_τ^{n−1}]` (2.0.6) and its piecewise
constant interpolant (2.0.7). Uniform partitions (Remark 2.0.3, (2.0.8)).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.Partition`](../../GradientFlows/Ch2/Scheme.lean#L49)
- [`GradientFlows.mmFunctionalP`](../../GradientFlows/Ch2/Scheme.lean#L156)
- [`GradientFlows.mmFunctionalP_two`](../../GradientFlows/Ch2/Scheme.lean#L159)
- [`GradientFlows.moreauYosidaP`](../../GradientFlows/Ch2/Scheme.lean#L169)
- [`GradientFlows.moreauYosidaP_two`](../../GradientFlows/Ch2/Scheme.lean#L172)
- [`GradientFlows.resolvent`](../../GradientFlows/Ch2/Scheme.lean#L181)
- [`GradientFlows.resolvent_two`](../../GradientFlows/Ch2/Scheme.lean#L184)
- [`GradientFlows.IsDiscreteSolution`](../../GradientFlows/Ch2/Scheme.lean#L194)
- [`GradientFlows.isDiscreteSolution_uniform_two`](../../GradientFlows/Ch2/Scheme.lean#L199)

### `AGS-2.0.6` — Minimizing movements and generalized minimizing movements

Definition 2.0.6, p. 42.

`MM(Φ; u₀)`: for every partition of small mesh there is a discrete solution whose initial energies
and distances behave as in (2.0.10) and which converges pointwise in `σ`. `GMM(Φ; u₀)`: the same
along one sequence of partitions with mesh → 0 (2.0.11).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.0.2`, `AGS-2.1`

- [`GradientFlows.IsGMM`](../../GradientFlows/Ch2/Scheme.lean#L277)
- [`GradientFlows.IsMM`](../../GradientFlows/Ch2/Scheme.lean#L287)
- [`GradientFlows.IsMM.isGMM`](../../GradientFlows/Ch2/Scheme.lean#L296)

### `AGS-2.1` — Topological assumptions

Section 2.1, pp. 42–43, Remarks 2.1.1–2.1.2.

`σ` Hausdorff, weaker than the metric topology, `d` sequentially `σ`-lsc (2.1.1); 2.1a `φ`
sequentially `σ`-lsc on `d`-bounded sets (2.1.2a); 2.1b coercivity: `φ_{τ*}(u*) > −∞` for some
`τ* > 0`, `u*` (2.1.2b); 2.1c `d`-bounded subsets of sublevels are sequentially `σ`-relatively
compact (2.1.2c). Remark 2.1.1: with `σ` the metric topology, compact sublevels (2.1.3c) imply
2.1a–c (for a lower semicontinuous `φ`).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.IsCompatibleTopology`](../../GradientFlows/Ch2/Scheme.lean#L213)
- [`GradientFlows.isCompatibleTopology_self`](../../GradientFlows/Ch2/Scheme.lean#L222)
- [`GradientFlows.SeqBounded`](../../GradientFlows/Ch2/Scheme.lean#L229)
- [`GradientFlows.SeqLSCOnBounded`](../../GradientFlows/Ch2/Scheme.lean#L233)
- [`GradientFlows.IsCoercive`](../../GradientFlows/Ch2/Scheme.lean#L238)
- [`GradientFlows.SeqCompactBoundedSublevels`](../../GradientFlows/Ch2/Scheme.lean#L243)
- [`GradientFlows.tauStar`](../../GradientFlows/Ch2/Scheme.lean#L249)
- [`GradientFlows.assumptions_of_isCompact_sublevel`](../../GradientFlows/Ch2/Discrete.lean#L173)

### `AGS-2.2.1` — Coercivity bounds for `Φ`

Lemma 2.2.1, p. 44, (2.2.1)–(2.2.7); Remark 2.2.4.

With `τ*(φ)` the supremum of admissible `τ*` (2.2.2): for `τ < τ* ≤ τ*(φ)`, the lower bound
(2.2.3) of `φ_τ(u)` and the distance bound (2.2.4) on sublevels of `Φ(τ, u; ·)`; in particular
these sublevels are bounded. Constants for general `p`: Remark 2.2.4.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.0.2`, `AGS-2.1`

- [`GradientFlows.add_rpow_le`](../../GradientFlows/Ch2/Discrete.lean#L35)
- [`GradientFlows.le_mmFunctionalP`](../../GradientFlows/Ch2/Discrete.lean#L61)
- [`GradientFlows.exists_le_mmFunctionalP`](../../GradientFlows/Ch2/Discrete.lean#L102)
- [`GradientFlows.le_moreauYosidaP`](../../GradientFlows/Ch2/Discrete.lean#L126)
- [`GradientFlows.dist_rpow_le_of_mmFunctionalP_le`](../../GradientFlows/Ch2/Discrete.lean#L135)
- [`GradientFlows.isBounded_sublevel_mmFunctionalP`](../../GradientFlows/Ch2/Discrete.lean#L144)

### `AGS-2.2.2` — Existence of discrete solutions

Corollary 2.2.2, pp. 44–45.

Under 2.1a–c, `Φ(τ, u; ·)` has a minimiser for `τ < τ*(φ)`; hence every initial datum and every
partition of mesh `< τ*(φ)` has a discrete solution.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.1`

- [`GradientFlows.resolvent_nonempty`](../../GradientFlows/Ch2/Discrete.lean#L238)
- [`GradientFlows.exists_isDiscreteSolution`](../../GradientFlows/Ch2/Discrete.lean#L337)

### `AGS-2.2.3` — Compactness of discrete solutions

Proposition 2.2.3, p. 45 (proof: Corollary 3.3.4); Remark 2.2.4.

Under 2.1a–c, if the initial data satisfy (2.2.8), a subsequence of discrete solutions converges
pointwise in `σ` to a curve in `AC^p_loc([0, ∞); X)` (2.2.9); if moreover the initial data
converge in `σ` with converging energies, the limit starts at `u₀` and lies in `GMM(Φ; u₀)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.3.4`

- [`GradientFlows.discreteSolution_compactness`](../../GradientFlows/Ch2/DiscreteCompactness.lean#L353)
- [`GradientFlows.exists_isGMM_of_mem_dom`](../../GradientFlows/Ch2/DiscreteCompactness.lean#L385)

### `AGS-2.3.0` — Relaxed slope

p. 45, (2.3.1).

`|∂⁻φ|(u)` = infimum of `liminf |∂φ|(u_n)` over sequences `u_n → u` in `σ` with bounded distance
and energy (2.3.1).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.4`, `AGS-2.1`

- [`GradientFlows.relaxedSlope`](../../GradientFlows/Ch2/Scheme.lean#L254)
- [`GradientFlows.relaxedSlope_le_metricSlope`](../../GradientFlows/Ch2/Scheme.lean#L259)

### `AGS-2.3.1` — GMM are curves of maximal slope I

Theorem 2.3.1, Remark 2.3.2, p. 46 (proof: Section 3.4, pp. 72).

Under 2.1a,b, if `|∂⁻φ|` is a weak upper gradient (2.3.2) and `φ` has the continuity property
(2.3.3), every `u ∈ GMM(Φ; u₀)` with `u₀ ∈ D(φ)` is a `p`-curve of maximal slope for `|∂⁻φ|`.
Remark 2.3.2: (2.3.2) holds when `|∂φ|` is sequentially `σ`-lsc (by Theorem 1.2.5).

Lean scope: See the hypotheses of the GMM and Corollary 3.3.4 formulations.

**Status** · accepted by Lean and independently reviewed. **Scope** · partial.

**Depends on** · `AGS-1.2.5`, `AGS-1.3.2`, `AGS-3.2.2`, `AGS-3.3.4`

- [`GradientFlows.DiscreteSolutionLimit.isCurveOfMaximalSlope_of_continuity`](../../GradientFlows/Ch2/WeakLimitCurve.lean#L207)
- [`GradientFlows.IsContinuousOnSlopeBounded`](../../GradientFlows/Ch2/WeakLimitCurve.lean#L33)
- [`GradientFlows.IsGMM.isCurveOfMaximalSlope_of_continuity`](../../GradientFlows/Ch2/GMMLimit.lean#L123)
- [`GradientFlows.DiscreteSolutionLimit.lintegral_Ioc_le`](../../GradientFlows/Ch2/LimitEnergy.lean#L247)
- [`GradientFlows.DiscreteSolutionLimit.energy_eq`](../../GradientFlows/Ch2/WeakLimitCurve.lean#L65)
- [`GradientFlows.isCurveOfMaximalSlope_of_lintegral_le_majorant`](../../GradientFlows/Ch2/WeakLimitCurve.lean#L181)

### `AGS-2.3.3` — GMM are curves of maximal slope II (energy identity)

Theorem 2.3.3, pp. 46–47 (proof: Section 3.4, pp. 71–72).

Under 2.1a,b, if `|∂⁻φ|` is a strong upper gradient, every `u ∈ GMM(Φ; u₀)` with `u₀ ∈ D(φ)` is a
curve of maximal slope and satisfies the energy identity (2.3.5)/(2.3.9); along the approximating
sequence the energies converge pointwise (2.3.6), the slopes in `L^q_loc` (2.3.7) and the discrete
speeds (2.3.4) in `L^p_loc` (2.3.8).

Lean scope: The energy identity and whole-sequence limits use the initial-energy hypotheses in the linked statements.

**Status** · accepted by Lean and independently reviewed. **Scope** · partial.

**Depends on** · `AGS-1.3.3`, `AGS-3.2.2`, `AGS-3.3.4`

**Errata** · `err:gmm-initial-energy`

- [`GradientFlows.IsGMM.isCurveOfMaximalSlope`](../../GradientFlows/Ch2/LimitEnergy.lean#L424)
- [`GradientFlows.DiscreteSolutionLimit.isCurveOfMaximalSlope`](../../GradientFlows/Ch2/LimitEnergy.lean#L324)
- [`GradientFlows.tendsto_energy_of_seq`](../../GradientFlows/Ch2/GMMLimit.lean#L74)
- [`GradientFlows.tendsto_integral_speed_and_slope_of_seq`](../../GradientFlows/Ch2/StrongLimits.lean#L599)
- [`GradientFlows.IsGMM.isCurveOfMaximalSlope_of_initial_energy`](../../GradientFlows/Ch2/InitialEnergy.lean#L39)
- [`GradientFlows.tendsto_energy_of_seq_of_initial_energy`](../../GradientFlows/Ch2/InitialEnergy.lean#L58)
- [`GradientFlows.IsGMM.congr_initial_energy`](../../GradientFlows/Ch2/InitialEnergy.lean#L31)
- [`GradientFlows.tendsto_integral_speed_and_slope_of_seq_of_initial_energy`](../../GradientFlows/Ch2/InitialEnergy.lean#L75)
- [`GradientFlows.tendsto_eLpNorm_speed_and_slope_of_seq_of_initial_energy`](../../GradientFlows/Ch2/InitialEnergy.lean#L119)
- [`GradientFlows.isCurveOfMaximalSlope_of_energy_le`](../../GradientFlows/Ch2/EnergyInequality.lean#L37)
- [`GradientFlows.TendstoWeakLpLoc.lintegral_rpow_le_liminf`](../../GradientFlows/Ch2/WeakLowerSemicontinuity.lean#L150)

### `AGS-2.3.6` — Lower semicontinuity of the slope under subgradient graph closure

Example 2.3.5 and Lemma 2.3.6, pp. 47–48.

Identify the local slope with the infimum of Fréchet subgradient norms. The relaxed slope equals
the local slope if the sequential graph condition (2.3.10b) holds and dual balls are weak-star
sequentially compact, in particular on a separable primal space. Alternatively topological closure
of the graph on bounded-energy, bounded-dual-norm sets suffices on any real normed space.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.4.0`, `AGS-2.3.0`

**Errata** · `err:weak-star-extraction`

- [`GradientFlows.relaxedSlope_eq_metricSlope_of_seqClosedSubdiffGraph`](../../GradientFlows/Ch2/BanachSlopeClosure.lean#L69)
- [`GradientFlows.relaxedSlope_eq_metricSlope_of_separable`](../../GradientFlows/Ch2/BanachSlopeClosure.lean#L84)
- [`GradientFlows.relaxedSlope_eq_metricSlope_of_closedSubdiffGraphOnBoundedSublevels`](../../GradientFlows/Ch2/BanachSlopeClosure.lean#L93)

### `AGS-2.3.7` — Existence for `C¹` perturbations of convex functionals

Theorem 2.3.7, p. 48.

`φ = φ₁ + φ₂` on a Banach space as in Corollary 1.4.5, coercive, with strongly compact bounded
sublevels: `GMM(Φ; u₀)` is nonempty for `u₀ ∈ D(φ)` and its elements solve the doubly nonlinear
inclusion (2.3.11) with the energy identity (2.3.12).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.4.1`, `AGS-1.4.5`, `AGS-2.2.3`, `AGS-2.3.3`

**Errata** · `err:gmm-initial-energy`

- [`GradientFlows.IsGMM.doublyNonlinear_of_c1Perturbation`](../../GradientFlows/Ch2/C1PerturbationExistence.lean#L225)
- [`GradientFlows.exists_doublyNonlinear_of_c1Perturbation`](../../GradientFlows/Ch2/C1PerturbationExistence.lean#L337)
- [`GradientFlows.exists_doublyNonlinear_of_c1Perturbation_finDim`](../../GradientFlows/Ch2/C1PerturbationExistence.lean#L382)
- [`GradientFlows.IsGMM.hilbertGradientFlow_of_c1Perturbation`](../../GradientFlows/Ch2/C1PerturbationExistence.lean#L417)
- [`GradientFlows.exists_hilbertGradientFlow_of_c1Perturbation`](../../GradientFlows/Ch2/C1PerturbationExistence.lean#L468)
- [`GradientFlows.IsACp.ae_differentiableAt_hilbert`](../../GradientFlows/Ch2/HilbertDerivative.lean#L383)

### `AGS-2.3.8` — Closure and the subgradient evolution

Theorem 2.3.8, p. 48. The promised proof is absent from Chapter 3. For a positive

The asserted implication from (2.3.10b) and (2.3.3) to (2.3.10a) under Section 2.1 fails.
A separable Banach space with the Radon–Nikodým property admits a compatible topology and a continuous
energy with local slope one and empty Fréchet subdifferential everywhere. Its generalized minimizing
movement cannot solve (2.3.11). The topology is described explicitly in `errata.tex`.

**Status** · refuted. **Scope** · full.

**Errata** · `err:closure-slope`

### `AGS-2.3.9` — Example in `Lᵖ(ℝᵈ)`

Remark 2.3.9, p. 49.

A semilinear functional on `Lᵖ(ℝᵈ)` satisfying (2.3.10b) for the weak topology.

**Status** · deferred. **Scope** · full.

**Depends on** · `AGS-2.3.8`

### `AGS-2.4.1` — `λ`-convexity along curves, geodesics, `λ`-geodesic convexity

pp. 49–50.

(2.4.1)–(2.4.3), Definitions 2.4.1–2.4.3; Remark 2.4.4 (Euclidean case, identity (2.4.4)).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`EVIPaper.Sec2.EndpointInequality`](../../EVIPaper/Found/G/Convexity.lean#L153)
- [`EVIPaper.Sec2.IsGeodesic`](../../EVIPaper/Found/G/Geodesic.lean#L83)
- [`GradientFlows.IsGeodesicallyConvex`](../../GradientFlows/Ch2/ConvexFunctional.lean#L57)
- [`GradientFlows.hilbert_norm_sq_convex_identity`](../../GradientFlows/Ch2/ConvexFunctional.lean#L114)
- [`GradientFlows.hilbert_lamConvex_iff_convexOn_sub_sq`](../../GradientFlows/Ch2/ConvexFunctional.lean#L128)
- [`GradientFlows.parallelogram_of_half_norm_sq_oneConvex`](../../GradientFlows/Ch2/ConvexFunctional.lean#L171)

### `AGS-2.4.5` — Convexity of `Φ` (Assumption 2.4.5)

Assumption 2.4.5, Remarks 2.4.6–2.4.7, pp. 50–52.

For `v₀, v₁ ∈ D(φ)` there is a curve `γ`, independent of `τ`, along which `Φ(τ, v₀; ·)` is
`(1/τ + λ)`-convex for all `0 < τ < 1/λ⁻`; equivalently (2.4.7a,b), and the consequence (2.4.7c).
`λ`-geodesic convexity implies it (computation (2.4.5)). Remark 2.4.6: (2.4.8), and for `λ ≥ 0`
`λ`-convexity along `γ` and (2.4.9). Remark 2.4.7 (`p ≠ 2`, `λ = 0`).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.0.2`, `AGS-2.4.1`

- [`GradientFlows.HasConvexMMFunctional`](../../GradientFlows/Ch2/ConvexFunctional.lean#L206)
- [`GradientFlows.IsGeodesicallyConvex.hasConvexMMFunctional`](../../GradientFlows/Ch2/ConvexFunctional.lean#L247)
- [`GradientFlows.endpointInequality_mmFunctional_iff`](../../GradientFlows/Ch2/ConvexFunctional.lean#L213)
- [`GradientFlows.ineq_247c_of_endpointInequality`](../../GradientFlows/Ch2/ConvexFunctional.lean#L277)
- [`GradientFlows.dist_le_mul_of_endpointInequality`](../../GradientFlows/Ch2/ConvexFunctional.lean#L309)
- [`GradientFlows.ineq_249_of_nonneg`](../../GradientFlows/Ch2/ConvexFunctional.lean#L436)
- [`GradientFlows.hasConvexMMFunctional_zero_iff`](../../GradientFlows/Ch2/ConvexFunctional.lean#L453)

### `AGS-2.4.8` — Coercivity of convex functionals

Lemma 2.4.8, pp. 52–53, (2.4.10)–(2.4.13).

Under Assumption 2.4.5 and the local lower bound (2.4.10): `τ*(φ) ≥ 1/λ⁻` (2.4.11); for `λ > 0`, `φ`
is bounded below and, if lsc, has a unique minimiser (2.4.12) (via completeness, without
compactness).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.1`, `AGS-2.4.5`

**Errata** · `err:coercive-inner-ball`

- [`GradientFlows.HasConvexMMFunctional.quadratic_lower_bound`](../../GradientFlows/Ch2/ConvexFunctional.lean#L540)
- [`GradientFlows.HasConvexMMFunctional.le_tauStar_of_neg`](../../GradientFlows/Ch2/ConvexFunctional.lean#L613)
- [`GradientFlows.HasConvexMMFunctional.tauStar_eq_top_of_nonneg`](../../GradientFlows/Ch2/ConvexFunctional.lean#L641)
- [`GradientFlows.HasConvexMMFunctional.tauStar_eq_top_of_zero`](../../GradientFlows/Ch2/ConvexFunctional.lean#L661)
- [`GradientFlows.HasConvexMMFunctional.bddBelow_of_pos`](../../GradientFlows/Ch2/ConvexFunctional.lean#L733)
- [`GradientFlows.HasConvexMMFunctional.existsUnique_minimizer_of_pos`](../../GradientFlows/Ch2/ConvexFunctional.lean#L745)

### `AGS-2.4.9` — Representation of the slope

Theorem 2.4.9, pp. 53–54.

Under Assumption 2.4.5: `|∂φ|(v) = sup_{w≠v} ((φ(v) − φ(w))/d(v, w) + λ d(v, w)/2)⁺` (2.4.14); for
`λ ≥ 0`, `|∂φ| = l_φ` (2.4.15); the comparison (2.4.17) of local and global slope.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.4`, `AGS-2.4.5`

- [`GradientFlows.lamSlopeQuotient`](../../GradientFlows/Ch2/ConvexSlope.lean#L42)
- [`GradientFlows.metricSlope_eq_iSup_lamSlopeQuotient`](../../GradientFlows/Ch2/ConvexSlope.lean#L88)
- [`GradientFlows.metricSlope_eq_globalSlope_of_hasConvexMMFunctional_nonneg`](../../GradientFlows/Ch2/ConvexSlope.lean#L257)
- [`GradientFlows.globalSlope_le_metricSlope_add_diam`](../../GradientFlows/Ch2/ConvexSlope.lean#L347)

### `AGS-2.4.10` — `|∂φ|` is a strong upper gradient and lsc

Corollary 2.4.10, p. 54.

Under Assumption 2.4.5, for `d`-lsc `φ`: `|∂φ|` is a strong upper gradient and `d`-lsc.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.5`, `AGS-2.4.9`

- [`GradientFlows.lowerSemicontinuous_metricSlope_of_hasConvexMMFunctional`](../../GradientFlows/Ch2/ConvexSlope.lean#L374)
- [`GradientFlows.isStrongUpperGradient_metricSlope_of_hasConvexMMFunctional`](../../GradientFlows/Ch2/ConvexSlope.lean#L497)

### `AGS-2.4.11` — Existence of curves of maximal slope I (metric compactness)

Corollary 2.4.11, pp. 54–55.

Assumption 2.4.5 (with `λ = 0` if `p ≠ 2`), and 2.1a,c for the metric topology: every
`u₀ ∈ D(φ)` starts a curve of maximal slope for `|∂φ|`, with the conclusions of Theorem 2.3.3.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.3`, `AGS-2.3.3`, `AGS-2.4.10`, `AGS-2.4.8`

- [`GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric`](../../GradientFlows/Ch2/ConvexExistence.lean#L150)
- [`GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_metric_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L181)
- [`GradientFlows.tendsto_energy_speed_slope_of_hasConvexMMFunctional_metric`](../../GradientFlows/Ch2/ConvexExistence.lean#L341)
- [`GradientFlows.tendsto_energy_speed_slope_of_hasConvexMMFunctional_metric_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L369)

### `AGS-2.4.12` — Existence of curves of maximal slope II (`σ`-compactness)

Corollary 2.4.12, p. 55.

As 2.4.11 for a general `σ`, assuming `|∂φ|` sequentially `σ`-lsc on bounded subsets of sublevels.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.3`, `AGS-2.3.3`, `AGS-2.4.10`, `AGS-2.4.8`

- [`GradientFlows.relaxedSlope_eq_metricSlope_of_seqLSC`](../../GradientFlows/Ch2/ConvexExistence.lean#L123)
- [`GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma`](../../GradientFlows/Ch2/ConvexExistence.lean#L212)
- [`GradientFlows.exists_isCurveOfMaximalSlope_of_hasConvexMMFunctional_sigma_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L243)
- [`GradientFlows.tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma`](../../GradientFlows/Ch2/ConvexExistence.lean#L273)
- [`GradientFlows.tendsto_energy_speed_slope_of_hasConvexMMFunctional_sigma_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L309)

### `AGS-2.4.13` — Energy and distance bounds for `λ > 0`

Lemma 2.4.13, p. 55.

`φ(u) − inf φ ≤ |∂φ|²(u)/(2λ)` (2.4.18); with the minimiser `ū`,
`(λ/2) d²(u, ū) ≤ φ(u) − φ(ū) ≤ |∂φ|²(u)/(2λ)` (2.4.19).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.5`, `AGS-2.4.8`, `AGS-2.4.9`

- [`GradientFlows.sub_le_metricSlope_mul_dist_sub`](../../GradientFlows/Ch2/ConvexSlope.lean#L780)
- [`GradientFlows.sub_le_metricSlope_sq_div`](../../GradientFlows/Ch2/ConvexSlope.lean#L809)
- [`GradientFlows.sub_iInf_le_metricSlope_sq_div`](../../GradientFlows/Ch2/ConvexSlope.lean#L841)
- [`GradientFlows.dist_sq_le_sub_minimizer`](../../GradientFlows/Ch2/ConvexSlope.lean#L885)
- [`GradientFlows.energy_dist_bounds_of_pos`](../../GradientFlows/Ch2/ConvexSlope.lean#L913)

### `AGS-2.4.14` — Exponential convergence

Theorem 2.4.14, p. 56.

For `λ > 0`, every curve of maximal slope for `|∂φ|` satisfies (2.4.21) for `t ≥ t₀ > 0`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.3.3`, `AGS-2.4.10`, `AGS-2.4.13`

- [`GradientFlows.IsCurveOfMaximalSlope.exponential_convergence`](../../GradientFlows/Ch2/ConvexSlope.lean#L934)

### `AGS-2.4.15` — Regularising effect for generalized minimizing movements

Theorem 2.4.15, Remarks 2.4.16–2.4.17, pp. 56–57 (proof: Section 3.4, pp. 73–74).

Under (2.4.10) and Assumption 2.4.5, every `u ∈ GMM(Φ; u₀)` is locally Lipschitz on `(0, ∞)`; the
right metric derivative exists everywhere and `u(t) ∈ D(|∂φ|)` for `t > 0`; monotonicity and the
bounds (2.4.23)–(2.4.24); the right-derivative equation (2.4.26) at every `t > 0`. Remark 2.4.16
(up to `t = 0` if `u₀ ∈ D(|∂φ|)`), Remark 2.4.17 (`p ≠ 2`, `λ = 0`: (2.4.27)–(2.4.28)).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.3.3`, `AGS-2.4.13`, `AGS-3.1.6`, `AGS-3.3.3`, `AGS-3.4.1`

**Errata** · `err:convex-energy-neg`, `err:regularity-initial-point`, `err:regularity-weak-topology`

- [`GradientFlows.convex_regularity_of_monotone_slope`](../../GradientFlows/Ch2/ConvexRegularity.lean#L687)
- [`GradientFlows.convex_regularity_of_monotone_slope_p`](../../GradientFlows/Ch2/ConvexRegularity.lean#L1972)
- [`GradientFlows.IsGMM.convex_regularity`](../../GradientFlows/Ch2/ConvexExistence.lean#L573)
- [`GradientFlows.IsGMM.convex_regularity_metric`](../../GradientFlows/Ch2/ConvexExistence.lean#L724)
- [`GradientFlows.IsGMM.convex_regularity_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L766)
- [`GradientFlows.IsGMM.convex_regularity_metric_p`](../../GradientFlows/Ch2/ConvexExistence.lean#L914)

### `AGS-3.1.2` — Monotonicity and continuity of `φ_τ`

Definition 3.1.1, Lemma 3.1.2, pp. 59–61. Assumes (3.1.4) (minimisers exist) where stated.

`(τ, u) ↦ φ_τ(u)` is continuous on `(0, τ*(φ)) × X`; the monotonicity relations (3.1.5) between
`τ₀ < τ₁`; the limits (3.1.6) as `τ ↓ 0`; `d⁻_τ(u) = d⁺_τ(u)` outside a countable set (3.1.7).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.1`

- [`GradientFlows.moreauYosidaP_antitone`](../../GradientFlows/Ch2/MoreauYosida.lean#L57)
- [`GradientFlows.dist_le_dist_of_mem_resolvent`](../../GradientFlows/Ch2/MoreauYosida.lean#L96)
- [`GradientFlows.dPlus`](../../GradientFlows/Ch2/MoreauYosida.lean#L281)
- [`GradientFlows.dMinus`](../../GradientFlows/Ch2/MoreauYosida.lean#L285)
- [`GradientFlows.dPlus_le_dMinus`](../../GradientFlows/Ch2/MoreauYosida.lean#L372)
- [`GradientFlows.dPlus_monotoneOn`](../../GradientFlows/Ch2/MoreauYosida.lean#L383)
- [`GradientFlows.countable_dMinus_ne_dPlus`](../../GradientFlows/Ch2/MoreauYosida.lean#L411)
- [`GradientFlows.eventually_dist_lt_of_mem_resolvent`](../../GradientFlows/Ch2/MoreauYosida.lean#L196)
- [`GradientFlows.tendsto_moreauYosidaP`](../../GradientFlows/Ch2/MoreauYosida.lean#L226)
- [`GradientFlows.eventually_lt_of_mem_resolvent`](../../GradientFlows/Ch2/MoreauYosida.lean#L262)
- [`GradientFlows.le_of_mem_resolvent`](../../GradientFlows/Ch2/MoreauYosida.lean#L271)
- [`GradientFlows.continuousOn_moreauYosidaP_prod`](../../GradientFlows/Ch2/JointContinuity.lean#L124)
- [`GradientFlows.exists_le_mmFunctionalP_uniform`](../../GradientFlows/Ch2/JointContinuity.lean#L90)

### `AGS-3.1.3` — Slope estimate

Lemma 3.1.3, p. 61.

`u_τ ∈ J_τ[u]` implies `|∂φ|(u_τ) ≤ d(u_τ, u)/τ` (3.1.9) (`p`-form (3.1.24)); `D(|∂φ|)` is dense
in `D(φ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.0.2`

- [`GradientFlows.metricSlope_le_of_mem_resolvent`](../../GradientFlows/Ch2/MoreauYosida.lean#L121)
- [`GradientFlows.mem_closure_finite_slope`](../../GradientFlows/Ch2/MoreauYosida.lean#L539)

### `AGS-3.1.4` — Derivative of `φ_τ`

Theorem 3.1.4, p. 62.

`τ ↦ φ_τ(u)` is locally Lipschitz with derivative `−d±_τ(u)²/(2τ²)` off the countable set (3.1.11);
the integrated identity (3.1.12) (`p`-forms (3.1.26)–(3.1.27)).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.2`

- [`GradientFlows.hasDerivAt_moreauYosidaP`](../../GradientFlows/Ch2/MoreauYosida.lean#L468)
- [`GradientFlows.continuousOn_moreauYosidaP`](../../GradientFlows/Ch2/DeGiorgi.lean#L70)
- [`GradientFlows.integral_deGiorgiIntegrand`](../../GradientFlows/Ch2/DeGiorgi.lean#L89)
- [`GradientFlows.deGiorgi_identity`](../../GradientFlows/Ch2/DeGiorgi.lean#L129)
- [`GradientFlows.abs_moreauYosidaP_sub_le`](../../GradientFlows/Ch2/DeGiorgi.lean#L38)

### `AGS-3.1.5` — Duality formula for the slope

Lemma 3.1.5, pp. 62–64.

`|∂φ|²(u)/2 = limsup_{τ→0} (φ(u) − φ_τ(u))/τ` (3.1.16) and the sequence statement (3.1.17)
(`p`-forms (3.1.24)–(3.1.25)).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.2`, `AGS-3.1.3`

- [`GradientFlows.metricSlope_rpow_div_le_limsup_moreauYosidaP`](../../GradientFlows/Ch2/SlopeDuality.lean#L137)
- [`GradientFlows.limsup_moreauYosidaP_le_metricSlope_rpow_div`](../../GradientFlows/Ch2/SlopeDuality.lean#L289)
- [`GradientFlows.metricSlope_rpow_div_eq_limsup_moreauYosidaP`](../../GradientFlows/Ch2/SlopeDuality.lean#L435)
- [`GradientFlows.exists_seq_tendsto_metricSlope_rpow`](../../GradientFlows/Ch2/SlopeDuality.lean#L448)

### `AGS-3.1.6` — Slope estimates for convex functionals

Theorem 3.1.6, pp. 64–65; Remark 3.1.7, p. 65.

Under Assumption 2.4.5: (3.1.20) (i), (3.1.21) for `λ ≥ 0` (ii), `sup_τ (φ − φ_τ)/τ = |∂φ|²/2`
for `λ ≥ 0` (3.1.22) (iii); `p`-forms for `λ = 0` (3.1.28)–(3.1.29).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.13`, `AGS-2.4.5`, `AGS-2.4.9`, `AGS-3.1.3`, `AGS-3.1.5`

- [`GradientFlows.slope_le_dist_le_moreauYosida_of_convex`](../../GradientFlows/Ch2/SlopeDuality.lean#L966)
- [`GradientFlows.moreauYosida_sub_le_metricSlope_sq_of_convex`](../../GradientFlows/Ch2/SlopeDuality.lean#L1041)
- [`GradientFlows.sub_iInf_resolvent_le_of_nonneg`](../../GradientFlows/Ch2/SlopeDuality.lean#L1115)
- [`GradientFlows.iSup_moreauYosida_eq_metricSlope_sq_div_two`](../../GradientFlows/Ch2/SlopeDuality.lean#L1161)
- [`GradientFlows.slope_estimates_p_of_zero`](../../GradientFlows/Ch2/SlopeDuality.lean#L1191)
- [`GradientFlows.iSup_moreauYosidaP_eq_metricSlope_rpow_div_of_zero`](../../GradientFlows/Ch2/SlopeDuality.lean#L1348)

### `AGS-3.2.1` — De Giorgi variational interpolation

Definition 3.2.1, p. 66.

`Ũ_τ(t) ∈ J_δ[U_τ^{n−1}]` for `t = t_{n−1} + δ` (3.2.1), the function `G_τ` (3.2.2), its Borel
measurability, and `|∂φ|(Ũ_τ) ≤ G_τ` (3.2.3).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.2`, `AGS-3.1.3`

- [`GradientFlows.IsDeGiorgiInterp`](../../GradientFlows/Ch2/APriori.lean#L54)
- [`GradientFlows.deGiorgiG`](../../GradientFlows/Ch2/APriori.lean#L48)
- [`GradientFlows.Partition.speed`](../../GradientFlows/Ch2/APriori.lean#L41)
- [`GradientFlows.metricSlope_le_deGiorgiG`](../../GradientFlows/Ch2/APriori.lean#L93)
- [`GradientFlows.DeGiorgiSetting`](../../GradientFlows/Ch2/APriori.lean#L58)
- [`GradientFlows.measurable_deGiorgiG`](../../GradientFlows/Ch2/DeGiorgiMeasurable.lean#L44)

### `AGS-3.2.2` — A priori estimates

Lemma 3.2.2, Remarks 3.2.3, 3.2.5, pp. 66–69.

The discrete energy identity (3.2.4) and, under (3.2.5), the bounds (3.2.6)–(3.2.7); the simpler
bounds when `φ` is bounded below (Remark 3.2.3); `p`-forms (Remark 3.2.5).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.2.1`, `AGS-3.1.4`, `AGS-3.2.1`, `AGS-3.2.4`

**Errata** · `err:ch3-interpolation-scale`

- [`GradientFlows.step_energy_identity`](../../GradientFlows/Ch2/APriori.lean#L132)
- [`GradientFlows.discrete_energy_identity`](../../GradientFlows/Ch2/APriori.lean#L199)
- [`GradientFlows.discrete_energy_sum`](../../GradientFlows/Ch2/APrioriBounds.lean#L72)
- [`GradientFlows.sub_le_toReal_of_coercive`](../../GradientFlows/Ch2/APrioriBounds.lean#L64)
- [`GradientFlows.dist_rpow_le_apriori`](../../GradientFlows/Ch2/APrioriBounds.lean#L92)
- [`GradientFlows.discrete_energy_le`](../../GradientFlows/Ch2/APrioriBounds.lean#L225)
- [`GradientFlows.dist_deGiorgiInterp_rpow_le`](../../GradientFlows/Ch2/APrioriBounds.lean#L250)

### `AGS-3.2.4` — Discrete Gronwall lemma

Lemma 3.2.4, p. 68.

(3.2.13) implies (3.2.14).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.discrete_gronwall_implicit`](../../GradientFlows/Ch2/DiscreteGronwall.lean#L24)

### `AGS-3.3.1` — Refined Ascoli–Arzelà theorem

Proposition 3.3.1, Remark 3.3.2, pp. 69–70.

Curves `u_n : [0, T] → K` with `K` sequentially `σ`-compact and the asymptotic modulus (3.3.2)–(3.3.3)
have a subsequence converging pointwise in `σ` to a curve that is `d`-continuous outside the
countable set `C` (3.3.4). Remark 3.3.2: `ω(s, t) = μ([s, t])` for a finite measure `μ`, `C` its atoms.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.1`

- [`GradientFlows.refinedAscoli`](../../GradientFlows/Ch2/RefinedAscoli.lean#L107)
- [`GradientFlows.refinedAscoli_of_pointwise`](../../GradientFlows/Ch2/RefinedAscoli.lean#L38)
- [`GradientFlows.IsCompatibleTopology.isComplete_of_isSeqCompact`](../../GradientFlows/Ch2/CompatibleTopology.lean#L41)
- [`GradientFlows.countable_measure_singleton_ne_zero`](../../GradientFlows/Ch2/MeasureModulus.lean#L22)
- [`GradientFlows.tendsto_measure_uIcc_of_measure_singleton_zero`](../../GradientFlows/Ch2/MeasureModulus.lean#L31)

### `AGS-3.3.3` — Helly's selection theorem

Lemma 3.3.3, p. 70.

A sequence of nonincreasing functions `[0, T] → [−∞, +∞]` has a pointwise convergent subsequence.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.helly_selection`](../../GradientFlows/Ch2/Helly.lean#L41)

### `AGS-3.3.4` — Compactness of discrete solutions, with limit inequalities

AGS (2008), Corollary 3.3.4, pp. 70–71, (3.3.7)–(3.3.13); Remark 3.2.5, p. 69.

For every real `1 < p`, the two interpolants converge pointwise in `σ` at every nonnegative time
to the same locally `AC^p` curve. The nonincreasing real energy limit bounds `φ(u(t))` from above
and agrees with the prescribed finite energy at zero. The nonnegative discrete speeds converge
weakly on every bounded interval to one `A` bounding the metric derivative almost everywhere.
At positive times the relaxed slope is at most `liminf G_n(t)^(p−1)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-2.1`, `AGS-2.2.2`, `AGS-3.2.2`, `AGS-3.3.1`, `AGS-3.3.3`

**Errata** · `err:ch3-discrete-solution-limit`, `err:ch3-interpolation-scale`

- [`GradientFlows.DiscreteSolutionLimit`](../../GradientFlows/Ch2/SolutionLimit.lean#L28)
- [`GradientFlows.discreteSolution_limit`](../../GradientFlows/Ch2/SolutionLimit.lean#L52)
- [`GradientFlows.discreteSolution_limit_of_family`](../../GradientFlows/Ch2/FamilyLimit.lean#L26)
- [`GradientFlows.TendstoWeakLpLoc`](../../GradientFlows/Ch2/WeakLpCompactness.lean#L490)
- `GradientFlows.DiscreteSolutionLimit.bounded`

### `AGS-3.4.1` — Monotone discrete quantities

Lemma 3.4.1, p. 73.

Under Assumption 2.4.5 with `λ|τ| > −1`: `n ↦ e^{λ_τ t_n} |∂φ|(U_τ^n)` and
`n ↦ e^{2 max(λ_τ,0) t_n}(φ(U_τ^n) − inf φ)` are nonincreasing (3.4.9), with `λ_τ` from (3.4.8).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.6`

- [`GradientFlows.lamTau`](../../GradientFlows/Ch2/SlopeDuality.lean#L1371)
- [`GradientFlows.lamTau_eq_iInf_log_div_step`](../../GradientFlows/Ch2/SlopeDuality.lean#L1410)
- [`GradientFlows.inv_one_add_le_exp_neg_lamTau`](../../GradientFlows/Ch2/SlopeDuality.lean#L1426)
- [`GradientFlows.antitone_exp_mul_metricSlope_discrete`](../../GradientFlows/Ch2/SlopeDuality.lean#L1441)
- [`GradientFlows.antitone_exp_posPart_mul_sub_iInf_discrete`](../../GradientFlows/Ch2/SlopeDuality.lean#L1618)

### `AGS-3.4.2` — Discrete exponential convergence

Corollary 3.4.2, p. 74.

For `λ > 0`: the discrete analogue (3.4.15) of (2.4.21).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.13`, `AGS-3.4.1`

- [`GradientFlows.discrete_exponential_convergence`](../../GradientFlows/Ch2/SlopeDuality.lean#L1588)
