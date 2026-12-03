# Chapter 4

### `AGS-4.0.1` — Assumption 4.0.1 and Remarks 4.0.2–4.0.3

pp. 76–77, (4.0.7)–(4.0.10), Assumption 4.0.1, Remarks 4.0.2, 4.0.3.

The predicate above. Remark 4.0.2: it holds for geodesically `λ`-convex `φ` on a space where
`½ d²(·, w)` is 1-convex along geodesics (CAT(0), Hilbert). Remark 4.0.3: it implies Assumption
2.4.5 (take `w = v₀`).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.0.2`, `AGS-2.4.5`

- [`GradientFlows.HasConvexMMFunctionalAllBases`](../../GradientFlows/Ch4/Assumption.lean#L35)
- [`GradientFlows.HasConvexMMFunctionalAllBases.hasConvexMMFunctional`](../../GradientFlows/Ch4/Assumption.lean#L41)
- [`GradientFlows.HasConvexMMFunctionalAllBases.mono`](../../GradientFlows/Ch4/Assumption.lean#L46)
- [`GradientFlows.hasConvexMMFunctionalAllBases_of_sqDist`](../../GradientFlows/Ch4/Assumption.lean#L59)

### `AGS-4.0.4` — Generation and main properties of the semigroup

pp. 77–79, Theorem 4.0.4, Remark 4.0.5.

(i) For `u₀ ∈ cl D(φ)` the minimizing movement is unique and given by the exponential formula
(4.0.11). (ii) It is a locally Lipschitz curve of maximal slope with `u(t) ∈ D(|∂φ|)` for `t > 0`,
with the bounds (4.0.12) when `λ ≥ 0`. (iii) It is the unique solution of the EVI (4.0.13) among
locally absolutely continuous curves with `u(t) → u₀`. (iv) `λ`-contraction (4.0.14). (v) For
`λ = 0` and `u₀ ∈ D(φ)`, the a priori estimate (4.0.15) for the uniform partition. Remark 4.0.5:
(4.0.16) is the integral form of (4.0.13) (equivalent, unique solution); (4.0.17) for `λ > 0`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.15`, `AGS-4.2.2`, `AGS-4.2.5`, `AGS-4.3.1`, `AGS-4.3.2`, `AGS-4.3.3`, `AGS-4.4.3`

- [`GradientFlows.IsEVISolution.metricSlope_lt_top`](../../GradientFlows/Ch4/MainTheorem.lean#L131)
- [`GradientFlows.IsEVISolution.lipschitzOnWith_Icc`](../../GradientFlows/Ch4/MainTheorem.lean#L253)
- [`GradientFlows.IsEVISolution.isCurveOfMaximalSlope`](../../GradientFlows/Ch4/MainTheorem.lean#L318)
- [`GradientFlows.IsEVIFlow.tendsto_iter_resolvent`](../../GradientFlows/Ch4/MainTheorem.lean#L581)
- [`GradientFlows.IsEVIFlow.existsUnique_minimizer_of_pos`](../../GradientFlows/Ch4/MainTheorem.lean#L658)
- [`GradientFlows.theorem_4_0_4`](../../GradientFlows/Ch4/MainTheorem.lean#L767)

### `AGS-4.0.6` — Asymptotics for `λ = 0`

p. 79, Corollary 4.0.6.

With a minimum point `ū`: `|∂φ|(u(t)) ≤ d(u₀, ū)/t`, `φ(u(t)) − φ(ū) ≤ d²(u₀, ū)/(2t)`, `t ↦ d(u(t), ū)`
nonincreasing (4.0.18); with compact sublevels, `u(t)` converges to a minimum point.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.0.4`

- [`GradientFlows.IsEVISolution.energy_sub_minimizer_le`](../../GradientFlows/Ch4/Asymptotics.lean#L64)
- [`GradientFlows.IsEVISolution.antitoneOn_dist_minimizer`](../../GradientFlows/Ch4/Asymptotics.lean#L72)
- [`GradientFlows.IsEVISolution.tendsto_minimizer_of_compact_sublevel`](../../GradientFlows/Ch4/Asymptotics.lean#L243)
- [`GradientFlows.IsEVISolution.metricSlope_dissipation_of_nonneg`](../../GradientFlows/Ch4/EVISlopeDissipation.lean#L129)
- [`GradientFlows.IsEVISolution.metricSlope_le_dist_minimizer_div`](../../GradientFlows/Ch4/EVISlopeDissipation.lean#L163)

### `AGS-4.0.7` — Error estimates for `λ = 0`

p. 80, Theorem 4.0.7, Remark 4.0.8.

(4.0.19)–(4.0.24): the a posteriori bound by `∑ τ_n² E_τ^n` with `E_τ^n` as in (4.0.20), and the a
priori bounds `|τ| (φ(u₀) − φ_T(u₀))` and `|τ|² |∂φ|²(u₀)/2`, on arbitrary partitions. Remark 4.0.8.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.4.3`

**Errata** · `err:ch4-4019-sum`, `err:ch4-447-node`, `err:ch4-nonnode-interp`

- [`GradientFlows.IsDiscreteSolution.dist_sq_le_sum_discreteE`](../../GradientFlows/Ch4/ErrorEstimates.lean#L568)
- [`GradientFlows.IsDiscreteSolution.sum_discreteE_le_moreauYosida`](../../GradientFlows/Ch4/ErrorEstimates.lean#L580)
- [`GradientFlows.IsDiscreteSolution.sum_discreteE_le_slope`](../../GradientFlows/Ch4/ErrorEstimates.lean#L595)
- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_moreauYosida`](../../GradientFlows/Ch4/ErrorEstimates.lean#L614)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_moreauYosida_of_isMM`](../../GradientFlows/Ch4/ErrorEstimates.lean#L634)
- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_slope`](../../GradientFlows/Ch4/ErrorEstimates.lean#L667)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_slope_of_isMM`](../../GradientFlows/Ch4/ErrorEstimates.lean#L691)

### `AGS-4.0.9` — Error estimates for `λ < 0`

p. 81, Theorem 4.0.9.

(4.0.26) for `u₀ ∈ D(φ)`, (4.0.27) for `u₀ ∈ D(|∂φ|)`, with `λ_τ` as in (4.0.25) and `|τ| < 1/(−λ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.1`, `AGS-4.2.3`, `AGS-4.4.4`

**Errata** · `err:ch4-nonnode-interp`

- [`GradientFlows.IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM_of_nonpos`](../../GradientFlows/Ch4/ErrorEstimates.lean#L516)
- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_of_neg`](../../GradientFlows/Ch4/ErrorEstimates.lean#L896)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_of_neg`](../../GradientFlows/Ch4/ErrorEstimates.lean#L924)
- [`GradientFlows.IsDiscreteSolution.sqrt_affineInterp_dist_sq_le_slope_of_neg`](../../GradientFlows/Ch4/ErrorEstimates.lean#L941)
- [`GradientFlows.IsDiscreteSolution.dist_le_slope_of_neg`](../../GradientFlows/Ch4/ErrorEstimates.lean#L1064)

### `AGS-4.0.10` — Error estimates for `λ > 0`

p. 81, Theorem 4.0.10.

(4.0.28) and (4.0.29), with `T_τ` the first node at or after `T`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.3`, `AGS-4.4.5`

**Errata** · `err:ch4-nonnode-interp`, `err:ch4-4029-const`

- [`GradientFlows.IsDiscreteSolution.exp_sqrt_affineInterp_dist_sq_le_of_isMM`](../../GradientFlows/Ch4/ErrorEstimates.lean#L222)
- [`GradientFlows.IsDiscreteSolution.exp_dist_le_of_isMM_of_le`](../../GradientFlows/Ch4/ErrorEstimates.lean#L533)
- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_of_pos`](../../GradientFlows/Ch4/ErrorEstimates.lean#L1343)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_of_pos`](../../GradientFlows/Ch4/ErrorEstimates.lean#L1463)
- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_slope_of_pos`](../../GradientFlows/Ch4/ErrorEstimates.lean#L1479)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_slope_of_pos`](../../GradientFlows/Ch4/ErrorEstimates.lean#L1579)

### `AGS-4.1.1` — Minimising sequences of `Φ(τ, u; ·)` converge

pp. 82–83, Lemma 4.1.1.

For `0 < τ < 1/λ⁻` and `u ∈ cl D(φ)`, a sequence with `limsup Φ(τ, u; v_n) ≤ φ_τ(u)` converges to the
unique element of `J_τ[u]`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.2`, `AGS-4.0.1`

- [`GradientFlows.tendsto_of_limsup_mmFunctionalP_le`](../../GradientFlows/Ch4/Resolvent.lean#L212)
- [`GradientFlows.exists_bot_lt_moreauYosidaP_two`](../../GradientFlows/Ch4/Resolvent.lean#L49)
- [`GradientFlows.dist_sq_le_of_mmFunctional_le`](../../GradientFlows/Ch4/Resolvent.lean#L124)
- [`GradientFlows.moreauYosidaP_two_eq_coe`](../../GradientFlows/Ch4/Resolvent.lean#L105)
- [`GradientFlows.continuous_moreauYosidaP_two_toReal`](../../GradientFlows/Ch4/Resolvent.lean#L278)

### `AGS-4.1.2` — Variational inequality for the resolvent

p. 83, Theorem 4.1.2.

(i) For `u ∈ cl D(φ)` and `λτ > −1` the minimiser `J_τ[u]` exists, is unique, and `J_τ` is
continuous on `cl D(φ)`. (ii) The discrete EVI (4.1.2) for `u_τ = J_τ[u]` and every `v ∈ D(φ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.1`

- [`GradientFlows.exists_resolvent_eq_singleton`](../../GradientFlows/Ch4/Resolvent.lean#L289)
- [`GradientFlows.tendsto_resolvent`](../../GradientFlows/Ch4/Resolvent.lean#L316)
- [`GradientFlows.resolvent_variational_ineq`](../../GradientFlows/Ch4/Resolvent.lean#L449)
- [`GradientFlows.resolvent_variational_ineq_of_mem_dom`](../../GradientFlows/Ch4/Resolvent.lean#L393)

### `AGS-4.1.3` — Variational inequalities for discrete solutions

p. 84, Corollary 4.1.3.

(4.1.3) at every step of a discrete solution on a variable partition.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.2`

- [`GradientFlows.IsDiscreteSolution.variational_ineq`](../../GradientFlows/Ch4/Resolvent.lean#L504)
- [`GradientFlows.IsDiscreteSolution.mem_closure_dom`](../../GradientFlows/Ch4/Resolvent.lean#L480)

### `AGS-4.1.4` — Interpolated variational inequality

pp. 84–86, (4.1.4)–(4.1.11), Theorem 4.1.4.

The affine interpolations (4.1.4)–(4.1.7), `D_τ^n` (4.1.8), the residual `R_τ` (4.1.9a)/(4.1.9b),
the bounds (4.1.10)–(4.1.11), and the differential inequality (4.1.12) a.e. on `(0, ∞)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.3`, `AGS-4.1.3`

- [`GradientFlows.Partition.ell`](../../GradientFlows/Ch4/Interpolation.lean#L46)
- [`GradientFlows.Partition.delayed`](../../GradientFlows/Ch4/Interpolation.lean#L51)
- [`GradientFlows.Partition.affineInterp`](../../GradientFlows/Ch4/Interpolation.lean#L55)
- [`GradientFlows.Partition.affineInterp_of_mem_Icc`](../../GradientFlows/Ch4/Interpolation.lean#L87)
- [`GradientFlows.Partition.hasDerivAt_affineInterp`](../../GradientFlows/Ch4/Interpolation.lean#L105)
- [`GradientFlows.discreteDerivSq`](../../GradientFlows/Ch4/Interpolation.lean#L130)
- [`GradientFlows.discreteE`](../../GradientFlows/Ch4/Interpolation.lean#L135)
- [`GradientFlows.residual`](../../GradientFlows/Ch4/Interpolation.lean#L140)
- [`GradientFlows.residual_eq`](../../GradientFlows/Ch4/Interpolation.lean#L153)
- [`GradientFlows.IsDiscreteSolution.slope_bounds`](../../GradientFlows/Ch4/Interpolation.lean#L265)
- [`GradientFlows.IsDiscreteSolution.residual_le`](../../GradientFlows/Ch4/Interpolation.lean#L303)
- [`GradientFlows.IsDiscreteSolution.interp_variational_ineq`](../../GradientFlows/Ch4/Interpolation.lean#L209)

### `AGS-4.1.5` — Comparison of two discrete solutions, `λ = 0`

pp. 86–87, Corollary 4.1.5.

The bilinear interpolation `d²_{τη}(t, s)` (4.1.14), the symmetry (4.1.19), the differential
inequality (4.1.15) off the two partitions, and the integral bound (4.1.16).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.4`

- [`GradientFlows.bilinearDistSq`](../../GradientFlows/Ch4/Comparison.lean#L283)
- [`GradientFlows.bilinearDistSq_symm`](../../GradientFlows/Ch4/Comparison.lean#L299)
- [`GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le_zero`](../../GradientFlows/Ch4/Comparison.lean#L573)
- [`GradientFlows.IsDiscreteSolution.bilinearDistSq_diag_le_zero`](../../GradientFlows/Ch4/Comparison.lean#L615)

### `AGS-4.1.6` — The variational inequality with `λ ≠ 0`

pp. 87–88, Lemma 4.1.6.

The concavity inequalities (4.1.20)–(4.1.21), `D_τ(t)` (4.1.22), and (4.1.23)–(4.1.24).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.4`

**Errata** · `err:ch4-4123-pos`

- [`GradientFlows.affineInterp_dist_le_sqrt`](../../GradientFlows/Ch4/Comparison.lean#L658)
- [`GradientFlows.interpStepDist`](../../GradientFlows/Ch4/Interpolation.lean#L126)
- [`GradientFlows.dist_interp_sq_sub_affineInterp_le`](../../GradientFlows/Ch4/Comparison.lean#L674)
- [`GradientFlows.IsDiscreteSolution.interp_variational_ineq_dist_of_nonpos`](../../GradientFlows/Ch4/Comparison.lean#L789)
- [`GradientFlows.IsDiscreteSolution.interp_variational_ineq_dist`](../../GradientFlows/Ch4/Comparison.lean#L759)

### `AGS-4.1.7` — Comparison of two discrete solutions, `λ ≠ 0`

p. 88, Corollary 4.1.7.

(4.1.25) and the Gronwall-type bound (4.1.26), with `R_τ` sup-integral (4.1.27).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.5`, `AGS-4.1.6`, `AGS-4.1.8`

**Errata** · `err:ch4-4123-pos`

- [`GradientFlows.residualSup`](../../GradientFlows/Ch4/Comparison.lean#L814)
- [`GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le_of_nonpos`](../../GradientFlows/Ch4/Comparison.lean#L1032)
- [`GradientFlows.IsDiscreteSolution.deriv_bilinearDistSq_diag_le`](../../GradientFlows/Ch4/Comparison.lean#L834)
- [`GradientFlows.IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le_of_le`](../../GradientFlows/Ch4/Comparison.lean#L1053)
- [`GradientFlows.IsDiscreteSolution.exp_sqrt_bilinearDistSq_diag_le`](../../GradientFlows/Ch4/Comparison.lean#L1201)

### `AGS-4.1.8` — A Gronwall lemma

pp. 88–89, Lemma 4.1.8, (4.1.28)–(4.1.33).

For locally absolutely continuous `x` with `(x²)' + 2λx² ≤ a + 2bx` a.e., the bound (4.1.29).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.gronwall_sq_sup_le`](../../GradientFlows/Ch4/Gronwall.lean#L144)
- [`GradientFlows.gronwall_sq_le`](../../GradientFlows/Ch4/Gronwall.lean#L281)
- [`GradientFlows.gronwall_sq_le_of_ac`](../../GradientFlows/Ch4/Gronwall.lean#L292)
- [`GradientFlows.gronwall_sq_le_of_isACp`](../../GradientFlows/Ch4/Gronwall.lean#L306)

### `AGS-4.2.1` — Integral bounds on the residuals

p. 90, Lemma 4.2.1, (4.2.1)–(4.2.6).

For `λ ≤ 0`, (4.2.1) bounds the weighted positive residual and squared defect. The proof on p. 90
also gives the corrected intermediate (4.2.2) and the original energy bound (4.2.3).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.2.2`, `AGS-4.1.4`, `AGS-4.1.6`

**Errata** · `err:ch4-weighted-defect`

- [`GradientFlows.IsDiscreteSolution.residual_integral_bounds`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L224)
- [`GradientFlows.IsDiscreteSolution.integral_posPart_residual_cell_le`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L85)
- [`GradientFlows.integral_interpStepDist_sq_cell`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L168)
- [`GradientFlows.IsDiscreteSolution.residual_integral_cell_le`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L177)
- [`GradientFlows.Partition.integral_ell`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L53)
- [`GradientFlows.Partition.integral_one_sub_ell_pow`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L33)
- [`GradientFlows.sq_integral_exp_mul_le`](../../GradientFlows/Ch4/ResidualIntegrals.lean#L121)

### `AGS-4.2.2` — Convergence for initial data of finite energy

p. 91, Theorem 4.2.2.

Under (4.2.7), the discrete solutions converge uniformly on bounded intervals as `|τ| ↓ 0`; the limit
is the unique minimizing movement, independent of the approximating initial data.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.2.2`, `AGS-4.1.7`, `AGS-4.2.1`

**Errata** · `err:ch4-422-mm`

- [`GradientFlows.tendstoUniformlyOn_interp`](../../GradientFlows/Ch4/Convergence.lean#L485)
- [`GradientFlows.eq_of_tendsto_interp`](../../GradientFlows/Ch4/Convergence.lean#L517)
- [`GradientFlows.exists_isMM`](../../GradientFlows/Ch4/Convergence.lean#L582)
- [`GradientFlows.IsMM.eq_of_isMM`](../../GradientFlows/Ch4/Convergence.lean#L645)
- [`GradientFlows.IsDiscreteSolution.dist_interp_le`](../../GradientFlows/Ch4/Convergence.lean#L191)
- [`GradientFlows.exists_dist_interp_le_of_families`](../../GradientFlows/Ch4/Convergence.lean#L381)
- [`GradientFlows.IsDiscreteSolution.comparison_terms_le`](../../GradientFlows/Ch4/Convergence.lean#L114)
- [`GradientFlows.IsDiscreteSolution.drop_le_apriori`](../../GradientFlows/Ch4/Convergence.lean#L260)
- [`GradientFlows.dist_interp_le_sqrt_bilinearDistSq`](../../GradientFlows/Ch4/Convergence.lean#L69)
- [`GradientFlows.exists_isDiscreteSolution_of_convex`](../../GradientFlows/Ch4/Convergence.lean#L560)
- [`GradientFlows.exists_real_le_moreauYosidaP_two`](../../GradientFlows/Ch4/Convergence.lean#L362)

### `AGS-4.2.3` — Error bounds against the limit

pp. 91–92, Corollary 4.2.3.

(4.2.10) for `λ = 0` and (4.2.11) for `λ ≠ 0`, at nodes `T ∈ P_τ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.5`, `AGS-4.1.7`, `AGS-4.2.1`, `AGS-4.2.2`

**Errata** · `err:ch4-4123-pos`

- [`GradientFlows.IsDiscreteSolution.dist_sq_le_of_isMM`](../../GradientFlows/Ch4/Convergence.lean#L888)
- [`GradientFlows.IsDiscreteSolution.exp_dist_le_of_isMM`](../../GradientFlows/Ch4/Convergence.lean#L790)
- [`GradientFlows.IsDiscreteSolution.exp_dist_le_of_isMM_of_le`](../../GradientFlows/Ch4/ErrorEstimates.lean#L533)
- [`GradientFlows.dist_node_le_sqrt_bilinearDistSq`](../../GradientFlows/Ch4/Convergence.lean#L684)
- [`GradientFlows.IsDiscreteSolution.integral_residual_le_mesh`](../../GradientFlows/Ch4/Convergence.lean#L712)
- [`GradientFlows.IsDiscreteSolution.dist_step_le_of_drop`](../../GradientFlows/Ch4/Convergence.lean#L732)
- [`GradientFlows.exists_family_tendsto`](../../GradientFlows/Ch4/Convergence.lean#L751)

### `AGS-4.2.4` — Two discrete solutions on the same partition

pp. 92–93, Lemma 4.2.4.

For `−1 < λ|τ| ≤ 0` and `T` in the `N`-th cell, (4.2.12).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.4.1`, `AGS-4.1.3`

- [`GradientFlows.IsDiscreteSolution.dist_sq_step_le`](../../GradientFlows/Ch4/SamePartition.lean#L46)
- [`GradientFlows.IsDiscreteSolution.exp_dist_sq_le`](../../GradientFlows/Ch4/SamePartition.lean#L119)
- [`GradientFlows.IsDiscreteSolution.exp_dist_sq_interp_le`](../../GradientFlows/Ch4/SamePartition.lean#L209)

### `AGS-4.2.5` — Convergence for initial data in the closure of the domain

p. 93, Corollary 4.2.5.

Under (4.2.13) the discrete solutions converge uniformly on bounded intervals to `S[u₀]`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.2`, `AGS-4.2.4`

- [`GradientFlows.tendstoUniformlyOn_interp_of_closure`](../../GradientFlows/Ch4/Convergence.lean#L1125)
- [`GradientFlows.eq_of_tendsto_interp_of_closure`](../../GradientFlows/Ch4/Convergence.lean#L1145)
- [`GradientFlows.exists_isMM_of_closure`](../../GradientFlows/Ch4/Convergence.lean#L1164)
- [`GradientFlows.IsMM.eq_of_isMM_of_closure`](../../GradientFlows/Ch4/MMEVI.lean#L956)
- [`GradientFlows.IsEVIFlow.tendstoUniformlyOn_interp`](../../GradientFlows/Ch4/EVIUniqueness.lean#L343)
- [`GradientFlows.exists_family_near`](../../GradientFlows/Ch4/Convergence.lean#L970)
- [`GradientFlows.exists_dist_interp_lt_of_closure`](../../GradientFlows/Ch4/Convergence.lean#L1077)
- [`GradientFlows.two_mul_le_lamTau`](../../GradientFlows/Ch4/Convergence.lean#L944)
- [`GradientFlows.IsDiscreteSolution.toReal_energy_antitone`](../../GradientFlows/Ch4/Convergence.lean#L959)

### `AGS-4.3.1` — `λ`-contraction of minimizing movements

pp. 93–94, Proposition 4.3.1.

(4.3.1) for `u₀, v₀ ∈ cl D(φ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.4`, `AGS-4.2.5`, `AGS-4.3.2`

- [`GradientFlows.dist_le_exp_of_tendsto_interp`](../../GradientFlows/Ch4/Convergence.lean#L1317)
- [`GradientFlows.IsMM.dist_le_exp`](../../GradientFlows/Ch4/Convergence.lean#L1352)
- [`GradientFlows.exp_dist_le_of_tendsto_interp_dom`](../../GradientFlows/Ch4/Convergence.lean#L1252)
- [`GradientFlows.tendsto_lamTau`](../../GradientFlows/Ch4/Convergence.lean#L1224)
- [`GradientFlows.IsMM.dist_le_exp_of_isEVI`](../../GradientFlows/Ch4/MMEVI.lean#L678)
- [`GradientFlows.theorem_4_0_4`](../../GradientFlows/Ch4/MainTheorem.lean#L767)

### `AGS-4.3.2` — The minimizing movement solves the EVI; regularizing bounds

pp. 94–95, Theorem 4.3.2.

The limit solves (4.0.13), with (4.3.3) and, for `λ ≥ 0`, (4.3.4); the integral form (4.3.5).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.15`, `AGS-4.1.4`, `AGS-4.2.5`, `AGS-4.3.1`

**Errata** · `err:ch4-iota-denom`

- [`GradientFlows.isEVISolution_of_tendsto_interp`](../../GradientFlows/Ch4/MMEVI.lean#L389)
- [`GradientFlows.IsMM.isEVISolution`](../../GradientFlows/Ch4/MMEVI.lean#L654)
- [`GradientFlows.isEVISolution_of_tendsto_interp_of_closure`](../../GradientFlows/Ch4/MMEVI.lean#L700)
- [`GradientFlows.exists_isMM_isEVISolution_of_closure`](../../GradientFlows/Ch4/MMEVI.lean#L746)
- [`GradientFlows.energy_le_moreauYosida_iota`](../../GradientFlows/Ch4/MMEVI.lean#L992)
- [`GradientFlows.iota`](../../GradientFlows/Ch4/MMEVI.lean#L974)
- [`GradientFlows.iota_eq`](../../GradientFlows/Ch4/MMEVI.lean#L976)
- [`GradientFlows.energy_le_average_le_moreauYosida`](../../GradientFlows/Ch4/MMEVI.lean#L1186)
- [`GradientFlows.integral_exp_energy_bounds`](../../GradientFlows/Ch4/MMEVI.lean#L1057)
- [`GradientFlows.weighted_evi`](../../GradientFlows/Ch4/MMEVI.lean#L1012)
- [`GradientFlows.IsEVISolution.metricSlope_le_dist_start_div`](../../GradientFlows/Ch4/EVISlopeDissipation.lean#L148)
- [`GradientFlows.IsEVISolution.metricSlope_sq_le_of_convex`](../../GradientFlows/Ch4/EVISlopeDissipation.lean#L175)
- [`GradientFlows.IsDiscreteSolution.integrated_evi`](../../GradientFlows/Ch4/MMEVI.lean#L58)
- [`EVIPaper.Sec2.IsEVISolution`](../../EVIPaper/Sec2/EVI.lean#L108)

### `AGS-4.3.3` — Uniqueness for the EVI and the semigroup property

pp. 95–96, Corollary 4.3.3.

The pointwise one-sided forms (4.3.6)–(4.3.7) of a continuous solution, the contraction
`d²(u(t), w(t)) ≤ e^{−2λt} d²(u₀, w₀)` of two solutions, uniqueness, and
`S[u₀](t + s) = S[S[u₀](t)](s)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.5`, `AGS-4.3.2`

**Errata** · `err:ch4-433-sign`

- [`GradientFlows.isEVISolution_of_ae_deriv_dist_sq`](../../GradientFlows/Ch4/EVIUniqueness.lean#L81)
- [`GradientFlows.isEVISolution_iff_ae_deriv_dist_sq`](../../GradientFlows/Ch4/EVIUniqueness.lean#L115)
- [`GradientFlows.isEVISolution_iff_ae_deriv_dist_sq_ereal`](../../GradientFlows/Ch4/EVIUniqueness.lean#L147)
- [`GradientFlows.evi_oneSided_derivatives_le`](../../GradientFlows/Ch4/EVIUniqueness.lean#L233)
- [`GradientFlows.evi_dist_sq_le_of_startsAt`](../../GradientFlows/Ch4/EVIUniqueness.lean#L276)
- [`EVIPaper.Sec2.evi_unique`](../../EVIPaper/Sec2/MS/Contraction.lean#L475)
- [`GradientFlows.isEVIFlow_of_solutions_on_closure`](../../GradientFlows/Ch4/EVIUniqueness.lean#L289)
- [`GradientFlows.exists_minimizingMovement_eviFlow`](../../GradientFlows/Ch4/EVIUniqueness.lean#L320)
- [`EVIPaper.Sec2.evi_flow_contraction`](../../EVIPaper/Sec2/MS/Contraction.lean#L482)
- [`GradientFlows.IsEVIFlow.tendstoUniformlyOn_interp`](../../GradientFlows/Ch4/EVIUniqueness.lean#L343)

### `AGS-4.3.4` — Derivative of the diagonal of a two-variable function

p. 96, Lemma 4.3.4.

For `d(s, t)` Lipschitz in each variable through one locally absolutely continuous `v`, the diagonal
`δ(t) = d(t, t)` is locally absolutely continuous and its derivative is a.e. bounded by the sum of the
two one-sided upper derivatives.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.1`

- [`GradientFlows.absolutelyContinuousOnInterval_diagonal`](../../GradientFlows/Ch4/DiagonalDeriv.lean#L112)
- [`GradientFlows.ae_deriv_diagonal_le`](../../GradientFlows/Ch4/DiagonalDeriv.lean#L127)

### `AGS-4.4.1` — The residual for `λ = 0`

pp. 97–98, Lemma 4.4.1.

`I_τ(T)` (4.4.1); (4.4.2)–(4.4.5).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.1.4`, `AGS-4.2.1`

**Errata** · `err:ch4-weighted-defect`

- [`GradientFlows.integral_residual_cell`](../../GradientFlows/Ch4/ResidualBounds.lean#L72)
- [`GradientFlows.integral_residual_partial_le`](../../GradientFlows/Ch4/ResidualBounds.lean#L86)
- [`GradientFlows.IsDiscreteSolution.integral_residual_partial_le_slope`](../../GradientFlows/Ch4/ResidualBounds.lean#L188)
- [`GradientFlows.IsDiscreteSolution.discreteE_le`](../../GradientFlows/Ch4/ResidualBounds.lean#L203)
- [`GradientFlows.integral_residual_eq_sum`](../../GradientFlows/Ch4/ResidualBounds.lean#L131)
- [`GradientFlows.intervalIntegrable_residual_cell`](../../GradientFlows/Ch4/Interpolation.lean#L187)
- [`GradientFlows.intervalIntegrable_residual_nodes`](../../GradientFlows/Ch4/ResidualBounds.lean#L61)
- [`GradientFlows.IsDiscreteSolution.zero_slope_bounds`](../../GradientFlows/Ch4/ResidualBounds.lean#L164)

### `AGS-4.4.2` — Bounds on `∑ τ_n² E_τ^n`

pp. 97–98, Corollary 4.4.2.

(4.4.7) for `U_τ^0 ∈ D(φ)`, (4.4.8) for `U_τ^0 ∈ D(|∂φ|)`, and the sharper (4.4.9) for uniform
partitions, via (4.4.10)–(4.4.11).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.1.2`, `AGS-4.4.1`

**Errata** · `err:ch4-447-node`

- [`GradientFlows.IsDiscreteSolution.sum_residual_le_moreauYosida`](../../GradientFlows/Ch4/ResidualBounds.lean#L232)
- [`GradientFlows.IsDiscreteSolution.sum_residual_le_slope`](../../GradientFlows/Ch4/ResidualBounds.lean#L342)
- [`GradientFlows.IsDiscreteSolution.step_mul_discreteE_le`](../../GradientFlows/Ch4/ResidualBounds.lean#L384)
- [`GradientFlows.IsDiscreteSolution.integral_residual_le_uniform`](../../GradientFlows/Ch4/ResidualBounds.lean#L426)
- [`GradientFlows.mul_moreauYosida_gap_le_sub_iInf`](../../GradientFlows/Ch4/ResidualBounds.lean#L330)

### `AGS-4.4.3` — Proof of (4.0.15) and Theorem 4.0.7

p. 98, Corollary 4.4.3 (stated for `λ ≥ 0`).



**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-4.2.3`, `AGS-4.4.2`

- [`GradientFlows.IsDiscreteSolution.affineInterp_dist_sq_le_uniform`](../../GradientFlows/Ch4/ErrorEstimates.lean#L705)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_uniform_of_isMM`](../../GradientFlows/Ch4/ErrorEstimates.lean#L748)
- [`GradientFlows.IsDiscreteSolution.dist_sq_le_div_of_uniform`](../../GradientFlows/Ch4/ErrorEstimates.lean#L766)

### `AGS-4.4.4` — Estimates for `λ < 0`

pp. 99–100, Proposition 4.4.4.

(4.4.12)–(4.4.14) and (4.4.15)–(4.4.16), via (4.4.17)–(4.4.18).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-3.4.1`, `AGS-4.1.4`, `AGS-4.1.7`

**Errata** · `err:ch4-4418-neg`

- [`GradientFlows.residualSup_le_of_cell_split`](../../GradientFlows/Ch4/OptimalBounds.lean#L151)
- [`GradientFlows.IsDiscreteSolution.residualSup_le_of_neg`](../../GradientFlows/Ch4/OptimalBounds.lean#L637)
- [`GradientFlows.IsDiscreteSolution.integral_exp_interpStepDist_sq_le_of_neg`](../../GradientFlows/Ch4/OptimalBounds.lean#L704)
- [`GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_neg`](../../GradientFlows/Ch4/OptimalBounds.lean#L828)

### `AGS-4.4.5` — Estimates for `λ > 0`

pp. 100–102, Proposition 4.4.5.

With `inf φ = 0`: (4.4.19)–(4.4.20) for `U_τ^0 ∈ D(φ)`, (4.4.21)–(4.4.22) for `U_τ^0 ∈ D(|∂φ|)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-2.4.13`, `AGS-3.4.1`, `AGS-4.1.4`

- [`GradientFlows.IsDiscreteSolution.residualSup_le_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1130)
- [`GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1296)
- [`GradientFlows.IsDiscreteSolution.integral_exp_interpStepDist_le_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1444)
- [`GradientFlows.IsDiscreteSolution.residualSup_le_slope_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1714)
- [`GradientFlows.IsDiscreteSolution.two_mul_integral_exp_interpStepDist_le_slope_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1873)
- [`GradientFlows.IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L1462)
- [`GradientFlows.IsDiscreteSolution.integral_exp_one_sub_ell_dist_sq_le_slope_of_pos`](../../GradientFlows/Ch4/OptimalBounds.lean#L2004)
