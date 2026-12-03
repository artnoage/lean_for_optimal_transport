# Chapter 6

### `AGS-6.0.0` — Monge (6.0.1) and Kantorovich (6.0.2) problems; existence of optimal plans

pp. 133–134, (6.0.1)–(6.0.2).

The Monge cost `inf {∫ c(x, t x) dμ : t#μ = ν}` and the Kantorovich cost `min {∫ c dγ : γ ∈ Γ(μ, ν)}`.
The Kantorovich minimum is attained for l.s.c. `c ≥ 0` on Radon spaces: `Γ(μ, ν)` is narrowly compact
(tightness, `AGS-5.2.2`) and the cost is narrowly l.s.c. ((5.1.15), `AGS-5.1.7`). The remark that the
two values agree for bounded continuous `c` and nonatomic `μ` (cited [81], [9], [128]) is a separate
entry `AGS-6.0.0b`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.7`, `AGS-5.2.1`, `AGS-5.2.2`

- [`GradientFlows.planCost`](../../GradientFlows/Ch6/Kantorovich.lean#L188)
- [`GradientFlows.kantorovichCost`](../../GradientFlows/Ch6/Kantorovich.lean#L193)
- [`GradientFlows.optimalPlans`](../../GradientFlows/Ch6/Kantorovich.lean#L198)
- [`GradientFlows.mongeCost`](../../GradientFlows/Ch6/Kantorovich.lean#L204)
- [`GradientFlows.kantorovichCost_le_mongeCost`](../../GradientFlows/Ch6/Kantorovich.lean#L228)
- [`GradientFlows.lowerSemicontinuous_lintegral`](../../GradientFlows/Ch6/Kantorovich.lean#L162)
- [`GradientFlows.exists_mem_optimalPlans`](../../GradientFlows/Ch6/Kantorovich.lean#L253)

### `AGS-6.0.0b` — Monge = Kantorovich for continuous bounded costs and nonatomic `μ`

p. 133.

Cited in the book ([81], [9]; unbounded costs under (6.1.8), [128]); not proved there.

**Status** · deferred. **Scope** · full.

**Depends on** · `AGS-6.0.0`

### `AGS-6.0.1` — Theorem 6.0.1 (Birkhoff) and optimal maps between empirical measures

pp. 134, Theorem 6.0.1.

The extreme points of the doubly stochastic matrices are the permutation matrices (Mathlib:
`Analysis/Convex/Birkhoff.lean`). Consequently, between two uniform empirical measures on `N`
distinct points each, some optimal plan is induced by a map (a permutation).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.0.0`

- [`GradientFlows.extremePoints_matrices_of_equal_marginals`](../../GradientFlows/Ch6/Empirical.lean#L28)
- [`GradientFlows.min_perm_cost_le_matrix_cost`](../../GradientFlows/Ch6/Empirical.lean#L45)
- [`GradientFlows.uniformEmpirical`](../../GradientFlows/Ch6/Empirical.lean#L81)
- [`GradientFlows.lintegral_empirical_plan`](../../GradientFlows/Ch6/Empirical.lean#L118)
- [`GradientFlows.empirical_plan_marginal_sums`](../../GradientFlows/Ch6/Empirical.lean#L140)
- [`GradientFlows.map_uniformEmpirical_of_perm`](../../GradientFlows/Ch6/Empirical.lean#L160)
- [`GradientFlows.exists_optimal_empirical_permutation`](../../GradientFlows/Ch6/Empirical.lean#L173)

### `AGS-6.0.2` — Theorem 6.0.2: optimal transport on the line

pp. 134–135, Theorem 6.0.2, (6.0.3).

Distribution function `F_μ(t) = μ((−∞, t))`, its generalised inverse `F_μ⁻¹(s) = sup {x : F_μ(x) ≤ s}`.
For `c = h(x − y)`, `h ≥ 0` convex with `p`-growth and `μ, ν ∈ P_p(ℝ)`: (i) for atomless `μ`,
`F_ν⁻¹ ∘ F_μ` is an optimal map, unique for strictly convex `h` (cited in the book); (ii) the optimal
cost is `∫₀¹ c(F_μ⁻¹(s), F_ν⁻¹(s)) ds` (6.0.3), for all `μ, ν` ("simple approximation").

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.15`, `AGS-6.0.0`, `AGS-6.1.4`

- [`GradientFlows.leftCDF`](../../GradientFlows/Ch6/Quantile.lean#L24)
- [`GradientFlows.quantile`](../../GradientFlows/Ch6/Quantile.lean#L51)
- [`GradientFlows.measurable_quantile`](../../GradientFlows/Ch6/Quantile.lean#L60)
- [`GradientFlows.map_quantile`](../../GradientFlows/Ch6/Quantile.lean#L113)
- [`GradientFlows.quantilePlan`](../../GradientFlows/Ch6/Quantile.lean#L122)
- [`GradientFlows.quantilePlan_Iic_prod_Iic`](../../GradientFlows/Ch6/Quantile.lean#L133)
- [`GradientFlows.eq_quantilePlan_of_ordered_support`](../../GradientFlows/Ch6/Quantile.lean#L218)
- [`GradientFlows.map_leftCDF_of_noAtoms`](../../GradientFlows/Ch6/Quantile.lean#L178)
- [`GradientFlows.quantile_leftCDF_ae`](../../GradientFlows/Ch6/Quantile.lean#L187)
- [`GradientFlows.map_quantile_leftCDF`](../../GradientFlows/Ch6/Quantile.lean#L196)
- [`GradientFlows.quantilePlan_optimal_of_swap`](../../GradientFlows/Ch6/LineTransport.lean#L98)
- [`GradientFlows.quantilePlan_optimal_convex`](../../GradientFlows/Ch6/LineTransport.lean#L140)
- [`GradientFlows.kantorovichCost_eq_lintegral_quantiles`](../../GradientFlows/Ch6/LineTransport.lean#L148)
- [`GradientFlows.graphPlan_quantile_optimal`](../../GradientFlows/Ch6/LineTransport.lean#L160)
- [`GradientFlows.mongeCost_eq_kantorovichCost_convex_line`](../../GradientFlows/Ch6/LineTransport.lean#L168)
- [`GradientFlows.planCost_lt_top_of_displacement_growth`](../../GradientFlows/Ch6/LineTransport.lean#L184)
- [`GradientFlows.exists_displacement_growth_bound`](../../GradientFlows/Ch6/LineTransport.lean#L280)
- [`GradientFlows.eq_quantilePlan_of_strictConvex`](../../GradientFlows/Ch6/LineTransport.lean#L229)
- [`GradientFlows.ae_eq_quantile_of_monge_minimizer`](../../GradientFlows/Ch6/LineTransport.lean#L259)

### `AGS-6.1.1` — Theorem 6.1.1: Kantorovich duality (6.1.1)

p. 135, Theorem 6.1.1.

For l.s.c. proper `c ≥ 0` on Radon spaces, `min (6.0.2) = sup {∫ ϕ dμ + ∫ ψ dν}` over bounded continuous
`ϕ, ψ` with `ϕ ⊕ ψ ≤ c`. The book cites the bounded continuous case and approximates `c` from below by
`c_h(x, y) = inf {c(x', y') ∧ h + h d(x, x') + h d(y, y')}` (compare (5.1.4)), with `min ∫ c_h ↑ min ∫ c`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.0`, `AGS-6.0.0`, `AGS-6.1.4`

- [`GradientFlows.kantorovichCost_eq_iSup`](../../GradientFlows/Ch6/Duality.lean#L334)
- [`GradientFlows.exists_dual_pair_of_lipschitz`](../../GradientFlows/Ch6/Duality.lean#L96)
- [`GradientFlows.iSup_kantorovichCost_costApprox`](../../GradientFlows/Ch6/Duality.lean#L299)
- [`GradientFlows.integral_add_integral_le_planCost`](../../GradientFlows/Ch6/Duality.lean#L227)

### `AGS-6.1.2` — Definition 6.1.2: c-transforms and c-concavity

p. 136, Definition 6.1.2, (6.1.2).

`u^c(y) = inf_x c(x, y) − u(x)`, `v^c(x) = inf_y c(x, y) − v(y)` (with `+∞` for the indeterminate sum);
c-concave = a c-transform = an infimum (6.1.2) of `c(·, yᵢ) + tᵢ`; `u^{cc} ≥ u` with equality iff `u`
is c-concave (and symmetrically).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.csub`](../../GradientFlows/Ch6/CTransform.lean#L49)
- [`GradientFlows.le_csub_iff`](../../GradientFlows/Ch6/CTransform.lean#L77)
- [`GradientFlows.cTransform`](../../GradientFlows/Ch6/CTransform.lean#L91)
- [`GradientFlows.cTransform'`](../../GradientFlows/Ch6/CTransform.lean#L95)
- [`GradientFlows.le_cTransform_iff`](../../GradientFlows/Ch6/CTransform.lean#L98)
- [`GradientFlows.le_cTransform'_iff`](../../GradientFlows/Ch6/CTransform.lean#L102)
- [`GradientFlows.le_cTransform'_cTransform`](../../GradientFlows/Ch6/CTransform.lean#L129)
- [`GradientFlows.cTransform_cTransform'_cTransform`](../../GradientFlows/Ch6/CTransform.lean#L139)
- [`GradientFlows.CConcave`](../../GradientFlows/Ch6/CTransform.lean#L151)
- [`GradientFlows.cConcave_iff`](../../GradientFlows/Ch6/CTransform.lean#L157)
- [`GradientFlows.cTransform'_eq_iInf`](../../GradientFlows/Ch6/CTransform.lean#L177)

### `AGS-6.1.3` — Definition 6.1.3: c-monotone sets

p. 136, Definition 6.1.3.

`Γ ⊂ X × Y` is c-monotone if `Σ c(xᵢ, y_{σ(i)}) ≥ Σ c(xᵢ, yᵢ)` for all finite families in `Γ` and
permutations `σ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.CMonotone`](../../GradientFlows/Ch6/CTransform.lean#L197)
- [`GradientFlows.CMonotone.mono`](../../GradientFlows/Ch6/CTransform.lean#L201)
- [`GradientFlows.CMonotone.closure`](../../GradientFlows/Ch6/CTransform.lean#L210)

### `AGS-6.1.4` — Theorem 6.1.4: necessary and sufficient optimality conditions

pp. 136–138, Theorem 6.1.4, (6.1.3)–(6.1.6).

(Necessity) An optimal plan with finite cost is concentrated on a c-monotone Borel set; for
continuous `c`, `supp γ` is c-monotone. (Sufficiency) For real-valued `c` and `μ, ν` satisfying
(6.1.3)–(6.1.4), a plan concentrated on a c-monotone Borel set is optimal, has finite cost, and admits a
pair of integrable potentials `(ϕ, ϕ^c)` attaining the value in (6.1.1), with `ϕ` c-concave. Steps: Rockafellar potential (6.1.5),
`ϕ + ϕ^c = c` on `Γ` (6.1.6), semi-integrability, null-Lagrangian identity.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.3.1`, `AGS-6.1.2`, `AGS-6.1.3`

**Errata** · `err:ch6-bounded-dual-attainment`

- [`GradientFlows.exists_cMonotone_of_mem_optimalPlans`](../../GradientFlows/Ch6/Optimality.lean#L56)
- [`GradientFlows.cMonotone_support_of_mem_optimalPlans'`](../../GradientFlows/Ch6/Optimality.lean#L168)
- [`GradientFlows.cMonotone_support_of_mem_optimalPlans`](../../GradientFlows/Ch6/SupportMonotone.lean#L51)
- [`GradientFlows.mem_optimalPlans_of_cMonotone`](../../GradientFlows/Ch6/Sufficiency.lean#L80)
- [`GradientFlows.exists_rockafellar_potential`](../../GradientFlows/Ch6/Rockafellar.lean#L246)
- [`GradientFlows.measurable_rockafellarPotential`](../../GradientFlows/Ch6/RockafellarMeasurable.lean#L76)
- [`GradientFlows.lowerSemicontinuous_iInf_add`](../../GradientFlows/Ch6/RockafellarMeasurable.lean#L37)
- [`GradientFlows.exists_isClosed_continuousOn`](../../GradientFlows/Ch6/Lusin.lean#L35)
- [`GradientFlows.exists_monotone_isCompact_continuousOn`](../../GradientFlows/Ch6/Lusin.lean#L77)

### `AGS-6.1.5` — Theorem 6.1.5: maximal Kantorovich potentials and (6.1.7)

p. 139, Theorem 6.1.5, (6.1.7).

Under (6.1.3)–(6.1.4), real-valued `c` and a finite supremum in (6.1.1): an integrable maximising pair `(ϕ, ϕ^c)`
exists, every optimal `γ` satisfies `ϕ(x) + ϕ^c(y) = c(x, y)` γ-a.e. (6.1.7), and conversely (6.1.7) for
a Borel `ϕ ∈ L¹(μ)` implies optimality. Definition: maximal Kantorovich potential.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.1.4`

**Errata** · `err:ch6-bounded-dual-attainment`

- [`GradientFlows.IsMaximalKantorovichPotential`](../../GradientFlows/Ch6/Potentials.lean#L144)
- [`GradientFlows.exists_isMaximalKantorovichPotential`](../../GradientFlows/Ch6/Potentials.lean#L156)
- [`GradientFlows.IsMaximalKantorovichPotential.ae_add_cTransform_eq`](../../GradientFlows/Ch6/Potentials.lean#L186)
- [`GradientFlows.mem_optimalPlans_of_ae_add_cTransform_eq`](../../GradientFlows/Ch6/Potentials.lean#L228)
- [`GradientFlows.ofReal_integral_add_integral_le_kantorovichCost`](../../GradientFlows/Ch6/Potentials.lean#L133)
- [`GradientFlows.ofReal_integral_add_integral_le_planCost`](../../GradientFlows/Ch6/Potentials.lean#L109)

### `AGS-6.1.6` — Remark 6.1.6: sufficient conditions for (6.1.3)–(6.1.4)

p. 139, Remark 6.1.6, (6.1.8).

`∫ c d(μ × ν) < ∞` (6.1.8) implies (6.1.3)–(6.1.4), and `c ≤ a ⊕ b` with `a ∈ L¹(μ)`, `b ∈ L¹(ν)`
implies (6.1.8).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.pos_measure_lintegral_lt_top_of_lintegral_prod_ne_top`](../../GradientFlows/Ch6/Potentials.lean#L52)
- [`GradientFlows.lintegral_prod_ne_top_of_le_add`](../../GradientFlows/Ch6/Potentials.lean#L62)

### `AGS-6.2.1` — Definition 6.2.1 and (6.2.1): Gaussian measures and Gaussian null sets

p. 140, Definition 6.2.1, (6.2.1).

Nondegenerate Gaussian measures on a separable Banach space (every `L ∈ X'` pushes `μ` to a
nondegenerate 1-D Gaussian); Gaussian null sets; stability (6.2.1) under continuous (surjective) linear
maps; in `ℝᵈ` nondegenerate Gaussians have the stated densities, so Gaussian null sets are the Lebesgue
null sets.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.2.8`

**Errata** · `err:ch6-gaussian-nondegenerate-zero`

- [`GradientFlows.IsNondegenerateGaussian`](../../GradientFlows/Ch6/GaussianRegular.lean#L64)
- [`GradientFlows.isNondegenerateGaussian_iff`](../../GradientFlows/Ch6/GaussianRegular.lean#L127)
- [`GradientFlows.IsNondegenerateGaussian.map_of_surjective`](../../GradientFlows/Ch6/GaussianRegular.lean#L108)
- [`GradientFlows.IsGaussianNull`](../../GradientFlows/Ch6/GaussianRegular.lean#L155)
- [`GradientFlows.isGaussianNull_empty`](../../GradientFlows/Ch6/GaussianRegular.lean#L158)
- [`GradientFlows.IsGaussianNull.subset`](../../GradientFlows/Ch6/GaussianRegular.lean#L168)
- [`GradientFlows.isGaussianNull_iUnion`](../../GradientFlows/Ch6/GaussianRegular.lean#L176)
- [`GradientFlows.IsGaussianNull.preimage_of_surjective`](../../GradientFlows/Ch6/GaussianRegular.lean#L182)
- [`GradientFlows.isNondegenerateGaussian_stdGaussian`](../../GradientFlows/Ch6/GaussianRegular.lean#L273)
- [`GradientFlows.stdGaussian_eq_withDensity`](../../GradientFlows/Ch6/GaussianRegular.lean#L281)
- [`GradientFlows.covarianceOperator`](../../GradientFlows/Ch6/GaussianRegular.lean#L358)
- [`GradientFlows.IsNondegenerateGaussian.eq_withDensity_gaussian`](../../GradientFlows/Ch6/GaussianRegular.lean#L431)
- [`GradientFlows.IsNondegenerateGaussian.absolutelyContinuous_volume`](../../GradientFlows/Ch6/GaussianRegular.lean#L531)
- [`GradientFlows.IsNondegenerateGaussian.volume_absolutelyContinuous`](../../GradientFlows/Ch6/GaussianRegular.lean#L539)
- [`GradientFlows.isGaussianNull_iff_volume_eq_zero`](../../GradientFlows/Ch6/GaussianRegular.lean#L580)
- [`GradientFlows.isGaussianNull_iff_addHaar_eq_zero`](../../GradientFlows/Ch6/GaussianRegular.lean#L591)

### `AGS-6.2.2` — Definition 6.2.2: regular measures

p. 140, Definition 6.2.2.

`P^r(X)`: measures vanishing on Gaussian null sets; nondegenerate Gaussian measures are regular; in `ℝᵈ`,
`P^r = {μ ≪ 𝓛ᵈ}`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.2.1`

**Errata** · `err:ch6-gaussian-nondegenerate-zero`

- [`GradientFlows.IsRegularMeasure`](../../GradientFlows/Ch6/GaussianRegular.lean#L191)
- [`GradientFlows.regularProbabilityMeasures`](../../GradientFlows/Ch6/GaussianRegular.lean#L195)
- [`GradientFlows.IsNondegenerateGaussian.isRegularMeasure`](../../GradientFlows/Ch6/GaussianRegular.lean#L201)
- [`GradientFlows.IsRegularMeasure.of_absolutelyContinuous`](../../GradientFlows/Ch6/GaussianRegular.lean#L205)
- [`GradientFlows.IsRegularMeasure.map_of_surjective`](../../GradientFlows/Ch6/GaussianRegular.lean#L210)
- [`GradientFlows.isRegularMeasure_iff_absolutelyContinuous_volume`](../../GradientFlows/Ch6/GaussianRegular.lean#L602)
- [`GradientFlows.isRegularMeasure_iff_absolutelyContinuous_addHaar`](../../GradientFlows/Ch6/GaussianRegular.lean#L613)
- [`GradientFlows.mem_regularProbabilityMeasures_iff_absolutelyContinuous_volume`](../../GradientFlows/Ch6/GaussianRegular.lean#L621)

### `AGS-6.2.3` — Theorem 6.2.3: Rademacher's theorem in separable Hilbert spaces

p. 140, Theorem 6.2.3.

A locally Lipschitz `φ : X → ℝ` is Gateaux differentiable off a Gaussian null set. Cited ([32,
Thm 5.11.1]); a substantial theorem (Aronszajn / Phelps). Only used for `AGS-6.2.10`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.2.1`

- [`GradientFlows.isGaussianNull_compl_gateauxSet`](../../GradientFlows/Ch6/GaussianRademacher.lean#L363)
- [`GradientFlows.isGaussianNull_compl_gateauxSet_of_lipschitz`](../../GradientFlows/Ch6/GaussianRademacher.lean#L354)
- [`GradientFlows.gateauxSet`](../../GradientFlows/Ch6/GaussianRademacher.lean#L138)
- [`GradientFlows.measurableSet_gateauxSet`](../../GradientFlows/Ch6/GaussianRademacher.lean#L155)
- [`GradientFlows.exists_hasLineDerivAt_of_dense`](../../GradientFlows/Ch6/GaussianRademacher.lean#L109)
- [`GradientFlows.measure_compl_gateauxSet_eq_zero`](../../GradientFlows/Ch6/GaussianRademacher.lean#L275)
- [`GradientFlows.IsNondegenerateGaussian.measure_eq_zero_of_slices`](../../GradientFlows/Ch6/GaussianSlice.lean#L79)
- [`GradientFlows.covOp`](../../GradientFlows/Ch6/GaussianSlice.lean#L40)

### `AGS-6.2.4` — Theorem 6.2.4: optimal transport maps in `ℝᵈ`

p. 141, Theorem 6.2.4, (6.2.2) (plus Remark 6.2.5(a) for bounded `supp ν`).

`c = h(x − y)`, `h ≥ 0` strictly convex, finite minimum, (6.1.3)–(6.1.4), `μ ≪ 𝓛ᵈ`: the optimal plan
is unique and induced by a Borel map `r(x) = x − (∂h)⁻¹(∇̃ϕ(x))` (6.2.2) for every c-concave maximal
potential `ϕ`. Proof by the locally Lipschitz truncations `ϕ_R` and approximate differentiability.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.2.1`, `AGS-5.3.1`, `AGS-5.5.1`, `AGS-5.5.4`, `AGS-6.1.4`, `AGS-6.1.5`, `AGS-6.2.2`, `AGS-6.2.6`

- [`GradientFlows.subdiffInv`](../../GradientFlows/Ch6/OptimalMap.lean#L59)
- [`GradientFlows.HasSubgradientAt.eq_of_strictConvexOn`](../../GradientFlows/Ch6/OptimalMap.lean#L65)
- [`GradientFlows.HasSubgradientAt.subdiffInv_eq`](../../GradientFlows/Ch6/OptimalMap.lean#L72)
- [`GradientFlows.approxGrad`](../../GradientFlows/Ch6/OptimalMap.lean#L80)
- [`GradientFlows.cTruncPotential`](../../GradientFlows/Ch6/OptimalMap.lean#L106)
- [`GradientFlows.lipschitzOnWith_cTruncPotential`](../../GradientFlows/Ch6/OptimalMap.lean#L128)
- [`GradientFlows.ae_differentiableAt_cTruncPotential`](../../GradientFlows/Ch6/OptimalMap.lean#L189)
- [`GradientFlows.hasSubgradientAt_of_hasFDerivAt_of_density_one`](../../GradientFlows/Ch6/OptimalMap.lean#L250)
- [`GradientFlows.eq_graphPlan_of_ae_snd_eq`](../../GradientFlows/Ch6/OptimalMap.lean#L359)
- [`GradientFlows.exists_measurable_graphPlan_of_ae_eq`](../../GradientFlows/Ch6/OptimalMap.lean#L392)
- [`GradientFlows.ae_approxDifferentiableAt_and_eq_sub_subdiffInv_of_isMaximalKantorovichPotential`](../../GradientFlows/Ch6/OptimalMap.lean#L458)
- [`GradientFlows.existsUnique_optimalPlan_and_map_of_strictConvex`](../../GradientFlows/Ch6/OptimalMap.lean#L629)
- [`GradientFlows.exists_locallyLipschitz_maximalPotential_of_isBounded_support`](../../GradientFlows/Ch6/OptimalMap.lean#L691)

### `AGS-6.2.5` — Remark 6.2.5: extensions (cited)

pp. 141–142, Remark 6.2.5.

(a) classical differential when `ν` has bounded support (proved in the proof of 6.2.4) — part of
`AGS-6.2.4`; the unbounded case is cited [82]. (b) measures vanishing on `𝓗^{d−1}`-finite sets [82].
(c) non strictly convex `h` (literature survey).

Lean scope: The bounded-support assertion in (a) is treated with Theorem 6.2.4.

**Status** · deferred. **Scope** · partial.

**Depends on** · `AGS-6.2.4`

### `AGS-6.2.6` — Definition 6.2.6: approximate second-order expansion

p. 142, Definition 6.2.6, (6.2.4).

`ϕ(y) = a + ⟨b, y − x⟩ + ⟨A(y − x), y − x⟩ + o(|y − x|²)` as `y → x` within a set of density 1; then
`a = ϕ̃(x)`, `b = ∇̃ϕ(x)`, `A` is unique (`∇̃²ϕ(x)`), and at a minimum `b = 0`, `A ≥ 0`.
(Check the factor of `A` against (5.5.4) and the proof of 6.2.7, which uses `∇²ϕ_{B,B',B''}/2`.)

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.1`

**Errata** · `err:ch6-approx-second-order-half`

- [`GradientFlows.HasApproxSecondOrderAt`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L164)
- [`GradientFlows.hasApproxSecondOrderAt_iff_tendsto`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L174)
- [`GradientFlows.exists_seq_tendsto_direction_of_hasDensity_compl_zero`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L60)
- [`GradientFlows.HasApproxSecondOrderAt.hasApproxLimitAt`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L201)
- [`GradientFlows.HasApproxSecondOrderAt.hasApproxFDerivAt`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L263)
- [`GradientFlows.HasApproxSecondOrderAt.unique`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L337)
- [`GradientFlows.ApproxSecondOrderAt`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L402)
- [`GradientFlows.approxHessian`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L407)
- [`GradientFlows.HasApproxSecondOrderAt.approxHessian_eq`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L412)
- [`GradientFlows.HasApproxSecondOrderAt.min_principle_of_eventually_ge`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L424)
- [`GradientFlows.HasApproxSecondOrderAt.min_principle_of_isLocalMin`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L544)
- [`GradientFlows.hasApproxSecondOrderAt_of_isLittleO`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L554)
- [`GradientFlows.HasApproxSecondOrderAt.congr_of_hasDensity_zero`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L565)
- [`GradientFlows.HasApproxSecondOrderAt.add`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L583)
- [`GradientFlows.HasApproxSecondOrderAt.neg`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L603)
- [`GradientFlows.HasApproxSecondOrderAt.sub`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L618)
- [`GradientFlows.HasApproxSecondOrderAt.smul`](../../GradientFlows/Ch6/ApproxSecondOrder.lean#L627)

### `AGS-6.2.7` — Theorem 6.2.7: approximate differentiability of the transport map

pp. 142–144, Theorem 6.2.7.

`h` strictly convex, superlinear, `C¹ ∩ C²(ℝᵈ \ {0})`, `∇²h > 0` off `0`; `μ ≪ 𝓛ᵈ`; finite minimum:
`r` is approximately differentiable `μ`-a.e. and `∇̃r(x)` is diagonalizable with nonnegative eigenvalues.
Proof: semiconcave localisations `ϕ_{B,B',B''}` and Aleksandrov (`AGS-5.5.4`), then `AGS-6.2.8`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.4`, `AGS-6.1.4`, `AGS-6.2.2`, `AGS-6.2.4`, `AGS-6.2.6`, `AGS-6.2.8`

**Errata** · `err:ch6-627-maximal-potential`

- [`GradientFlows.convexMcShane`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L47)
- [`GradientFlows.convexMcShane_eq_on`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L66)
- [`GradientFlows.convexOn_convexMcShane`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L80)
- [`GradientFlows.aleksandrov_of_semiconcaveOn_closedBall`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L191)
- [`GradientFlows.isSymmetric_fderiv_gradient_of_contDiffAt`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L312)
- [`GradientFlows.isLittleO_taylor_of_contDiffAt`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L340)
- [`GradientFlows.convexOn_quad_sub_of_norm_hessian_le`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L424)
- [`GradientFlows.hasFDerivAt_subdiffInv_of_ne_zero`](../../GradientFlows/Ch6/SemiconcaveHessian.lean#L504)
- [`GradientFlows.existsUnique_optimalPlan_and_map_of_finiteCost`](../../GradientFlows/Ch6/TransportRegularity.lean#L300)
- [`GradientFlows.ae_approxDifferentiableAt_and_diagonalizable_optimalMap`](../../GradientFlows/Ch6/TransportRegularity.lean#L821)

### `AGS-6.2.8` — Lemma 6.2.8: `I + AB` is diagonalizable with nonnegative eigenvalues

p. 144, Lemma 6.2.8.

`A, B` symmetric, `A` positive definite, `−B ≤ A⁻¹` ⇒ `I + AB` is diagonalizable with nonnegative
eigenvalues (similar to the symmetric `I + CBC`, `C = A^{1/2}`).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.exists_posDef_sqrt_of_isSymmetric`](../../GradientFlows/Ch6/MatrixDiagonalizable.lean#L109)
- [`GradientFlows.diagonalizable_id_add_comp_of_posDef`](../../GradientFlows/Ch6/MatrixDiagonalizable.lean#L178)
- [`GradientFlows.diagonalizable_id_add_comp_clm`](../../GradientFlows/Ch6/MatrixDiagonalizable.lean#L282)

### `AGS-6.2.9` — Theorem 6.2.9: distributional derivative of `r`

pp. 144–146, Theorem 6.2.9, (6.2.5)–(6.2.6).

Let μ and ν be regular probabilities on ℝᵈ with bounded target support, let `h ≥ 0` be strictly
convex and superlinear, and assume finite minimum cost for `c(x,y) = h(x−y)`. For the optimal map,
(i) if `h ∈ C²` is locally uniformly convex, the canonical extension is locally of bounded variation
with nonnegative distributional divergence. (ii) If h is C² away from zero and `∇h(0) = 0`, there
are uniformly bounded `rₖ ∈ BV_loc` with `D · rₖ ≥ 0` and `μ{rₖ ≠ r} → 0`.

**Status** · open. **Scope** · full.

**Depends on** · `AGS-5.4.1`, `AGS-6.1.4`, `AGS-6.2.4`

### `AGS-6.2.10` — Theorem 6.2.10: optimal transport maps in Hilbert spaces

pp. 147–148, Theorem 6.2.10, (6.2.7)–(6.2.8).

`X` separable Hilbert, `μ ∈ P_p^r(X)`, `ν ∈ P_p(X)`, `c = |x − y|^p / p`: the optimal plan is unique and
induced by `r ∈ L^p(μ; X)`; for bounded `supp ν`, `r(x) = x − |∇ϕ(x)|^{q−2} ∇ϕ(x)` (6.2.7) with a locally
Lipschitz c-concave maximal potential (6.2.8).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.1.4`, `AGS-6.1.5`, `AGS-6.1.6`, `AGS-6.2.2`, `AGS-6.2.3`, `AGS-6.2.4`

- [`GradientFlows.existsUnique_optimalMap_hilbert`](../../GradientFlows/Ch6/HilbertMaps.lean#L247)
- [`GradientFlows.canonicalPotential_hilbert`](../../GradientFlows/Ch6/HilbertMaps.lean#L396)
- [`GradientFlows.exists_canonicalPotential_hilbert`](../../GradientFlows/Ch6/HilbertMaps.lean#L630)
- [`GradientFlows.infPot`](../../GradientFlows/Ch6/HilbertMaps.lean#L153)
- [`GradientFlows.pCost`](../../GradientFlows/Ch6/HilbertMaps.lean#L35)
- [`GradientFlows.locallyLipschitz_infPot`](../../GradientFlows/Ch6/HilbertMaps.lean#L184)
- [`GradientFlows.inner_gradient_eq_of_isMinOn`](../../GradientFlows/Ch6/HilbertMaps.lean#L57)
- [`GradientFlows.eq_sub_of_isMinOn`](../../GradientFlows/Ch6/HilbertMaps.lean#L95)
- [`GradientFlows.rpow_smul_rpow_smul_eq`](../../GradientFlows/Ch6/HilbertMaps.lean#L76)

### `AGS-6.2.11` — Remark 6.2.11: essential injectivity of the transport map

p. 148, Remark 6.2.11.

If also `ν` is regular, `r` is `μ`-essentially injective (`s ∘ r = id` `μ`-a.e. with `s` the reverse map).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.2.10`, `AGS-6.2.4`

- [`GradientFlows.planCost_map_swap`](../../GradientFlows/Ch6/Injectivity.lean#L32)
- [`GradientFlows.kantorovichCost_swap`](../../GradientFlows/Ch6/Injectivity.lean#L38)
- [`GradientFlows.map_swap_mem_optimalPlans`](../../GradientFlows/Ch6/Injectivity.lean#L50)
- [`GradientFlows.ae_comp_eq_of_optimalMaps`](../../GradientFlows/Ch6/Injectivity.lean#L64)
- [`GradientFlows.exists_injOn_of_ae_comp_eq`](../../GradientFlows/Ch6/Injectivity.lean#L86)
- [`GradientFlows.ae_injective_optimalMap_hilbert`](../../GradientFlows/Ch6/Injectivity.lean#L104)
- [`GradientFlows.ae_injective_optimalMap_of_strictConvex`](../../GradientFlows/Ch6/Injectivity.lean#L136)

### `AGS-6.2.12` — Proposition 6.2.12: strict monotonicity of `r` for `p = 2`

p. 148, Proposition 6.2.12, (6.2.9).

`μ, ν ∈ P_2^r(ℝᵈ)`, `c = |x − y|²/2`: `∇r > 0` `μ`-a.e. and `⟨r(x₁) − r(x₂), x₁ − x₂⟩ > 0` for
every pair of distinct points outside one `μ`-null set (6.2.9). The printed formula omits
`x₁ ≠ x₂` (see `err:ch6-strict-monotonicity-diagonal`). Uses Aleksandrov and Lemma 5.5.3.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.3`, `AGS-5.5.4`, `AGS-6.2.13`, `AGS-6.2.4`

**Errata** · `err:ch6-strict-monotonicity-diagonal`

- [`GradientFlows.strictMono_optimalMap_quadCost`](../../GradientFlows/Ch6/StrictMonotone.lean#L287)
- [`GradientFlows.quadTrunc`](../../GradientFlows/Ch6/StrictMonotone.lean#L203)
- [`GradientFlows.convexOn_quadTrunc`](../../GradientFlows/Ch6/StrictMonotone.lean#L228)
- [`GradientFlows.hasSubgradientAt_quadTrunc`](../../GradientFlows/Ch6/StrictMonotone.lean#L250)
- [`GradientFlows.SubgradExpansion`](../../GradientFlows/Ch6/StrictMonotone.lean#L49)
- [`GradientFlows.SubgradExpansion.inner_pos`](../../GradientFlows/Ch6/StrictMonotone.lean#L110)
- [`GradientFlows.SubgradExpansion.inner_nonneg`](../../GradientFlows/Ch6/StrictMonotone.lean#L90)
- [`GradientFlows.pos_inner_of_isSymmetric_of_det_ne_zero`](../../GradientFlows/Ch6/StrictMonotone.lean#L157)

### `AGS-6.2.13` — §6.2.3: the quadratic case

pp. 149–150, §6.2.3, (6.2.10)–(6.2.11).

For quadratic cost on a Hilbert space, `u` is c-concave exactly when `ũ = ‖·‖²/2 − u` is
lower semicontinuous, has convex real epigraph, and either never equals −∞ or equals −∞ everywhere.
The c-transform corresponds to the Legendre–Fenchel conjugate. Cyclically monotone sets are
precisely the sets contained in the subdifferential graph of a convex lower semicontinuous function.
For `μ, ν ∈ P₂(X)`, optimality is equivalent to cyclic monotonicity of the support and to
Fenchel–Young equality (6.2.11). Brenier's theorem gives the optimal map for a regular source.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-6.1.2`, `AGS-6.1.3`, `AGS-6.1.4`, `AGS-6.1.5`, `AGS-6.2.10`, `AGS-6.2.11`, `AGS-6.2.4`

**Errata** · `err:ch6-quadratic-improper`, `err:ch6-strict-monotonicity-diagonal`

- [`GradientFlows.cConcave_quadCost_iff`](../../GradientFlows/Ch6/Quadratic.lean#L741)
- [`GradientFlows.fenchelConj_fenchelConj_eq`](../../GradientFlows/Ch6/Quadratic.lean#L718)
- [`GradientFlows.quadTilde_cTransform`](../../GradientFlows/Ch6/Quadratic.lean#L208)
- [`GradientFlows.cMonotone_quadCost_iff`](../../GradientFlows/Ch6/Quadratic.lean#L146)
- [`GradientFlows.cMonotone_iff_cCyclicMonotone`](../../GradientFlows/Ch6/Quadratic.lean#L46)
- [`GradientFlows.exists_convex_of_cyclicallyMonotone`](../../GradientFlows/Ch6/Quadratic.lean#L366)
- [`GradientFlows.cyclicallyMonotone_of_subgradient`](../../GradientFlows/Ch6/Quadratic.lean#L386)
- [`GradientFlows.add_fenchelConj_eq_iff`](../../GradientFlows/Ch6/Quadratic.lean#L289)
- [`GradientFlows.optimal_tfae_quadCost`](../../GradientFlows/Ch6/Quadratic.lean#L564)
- [`GradientFlows.exists_convex_potential_quadCost`](../../GradientFlows/Ch6/Quadratic.lean#L538)
- [`GradientFlows.mem_optimalPlans_of_fenchel`](../../GradientFlows/Ch6/Quadratic.lean#L515)
- [`GradientFlows.brenier_hilbert`](../../GradientFlows/Ch6/Quadratic.lean#L780)
- [`GradientFlows.brenier_euclidean`](../../GradientFlows/Ch6/Quadratic.lean#L807)
- [`GradientFlows.strictMono_optimalMap_quadCost`](../../GradientFlows/Ch6/StrictMonotone.lean#L287)
