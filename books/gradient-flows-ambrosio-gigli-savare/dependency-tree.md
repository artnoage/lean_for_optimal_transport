# Chapter 1

### `AGS-1.1.1` — Absolutely continuous curves of class `AC^p`

Definition 1.1.1, p. 23, (1.1.1).

A curve `v` on `I` is in `AC^p(I; X)` if some `m ∈ Lp(I)` bounds every distance by an
integral: `d(v(s), v(t)) ≤ ∫_s^t m` for `s ≤ t` in `I`. `AC(I; X)` is the case `p = 1`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.IsACp`](../../GradientFlows/Ch1/MetricDerivative.lean#L40)

### `AGS-1.1.1a` — Basic properties of `AC^p` curves

p. 24, the paragraph after (1.1.2).

Curves in `AC^p` are (uniformly) continuous on `I`; on a complete space they have one-sided
limits at finite endpoints, and for `p = 1` also at infinite ones.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.1`, `AGS-1.1.2`

- [`GradientFlows.IsACp.continuousOn`](../../GradientFlows/Ch1/MetricDerivative.lean#L383)
- [`GradientFlows.IsACp.uniformContinuousOn`](../../GradientFlows/Ch1/Endpoints.lean#L60)
- [`GradientFlows.IsACp.exists_limit_within`](../../GradientFlows/Ch1/Endpoints.lean#L109)
- [`GradientFlows.IsACp.exists_limit_atTop`](../../GradientFlows/Ch1/Endpoints.lean#L117)
- [`GradientFlows.IsACp.exists_limit_atBot`](../../GradientFlows/Ch1/Endpoints.lean#L125)

### `AGS-1.1.2` — Metric derivative

Theorem 1.1.2, p. 24, (1.1.3)–(1.1.4).

For `v ∈ AC^p(I; X)` the limit `|v'|(t) = lim_{s→t} d(v(s), v(t)) / |s − t|` exists for a.e.
`t ∈ I`; `|v'| ∈ Lp(I)`; it is admissible in (1.1.1); and it is minimal: `|v'| ≤ m` a.e. for
every admissible `m`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.1`

- [`GradientFlows.metricDeriv`](../../GradientFlows/Ch1/MetricDerivative.lean#L46)
- [`GradientFlows.IsACp.ae_tendsto_metricDeriv`](../../GradientFlows/Ch1/MetricDerivative.lean#L431)
- [`GradientFlows.IsACp.memLp_metricDeriv`](../../GradientFlows/Ch1/MetricDerivative.lean#L483)
- [`GradientFlows.IsACp.dist_le_integral_metricDeriv`](../../GradientFlows/Ch1/MetricDerivative.lean#L473)
- [`GradientFlows.IsACp.ae_tendsto_dist_div`](../../GradientFlows/Ch1/MetricDerivative.lean#L445)
- [`GradientFlows.metricDeriv_le_ofReal_of_memLp`](../../GradientFlows/Ch1/MetricDerivative.lean#L397)
- [`GradientFlows.metricDeriv_le_of_memLp`](../../GradientFlows/Ch1/MetricDerivative.lean#L413)
- [`GradientFlows.IsACp.isACp_witness_metricDeriv`](../../GradientFlows/Ch1/MetricDerivative.lean#L497)
- [`GradientFlows.distDerivSup`](../../GradientFlows/Ch1/MetricDerivative.lean#L224)
- [`GradientFlows.ae_metricDeriv_eq_distDerivSup`](../../GradientFlows/Ch1/MetricDerivative.lean#L308)
- [`GradientFlows.metricDeriv_le_of_dist_le_integral`](../../GradientFlows/Ch1/MetricDerivative.lean#L150)

### `AGS-1.1.3` — Absolutely continuous curves in reflexive and dual Banach spaces

Remark 1.1.3, p. 25, (1.1.5)–(1.1.6).

The remark characterises `AC^p` curves by a derivative that recovers every increment by integration
and whose norm equals the metric speed a.e. For reflexive Banach spaces the derivative is a norm
derivative in `Lᵖ`. For dual Banach spaces the intended derivative is weak-* and belongs to
`Lᵖ_{w*}`. The predual matters for this second statement.

Lean scope: Lean covers the finite-dimensional case.

**Status** · accepted by Lean and independently reviewed. **Scope** · partial.

**Depends on** · `AGS-1.1.2`, `AGS-1.1.4L`

**Additional hypotheses** · `hd (a.e. norm differentiability in the general Banach-space integral formula)`

**Errata** · `err:weak-star`

- [`GradientFlows.isACp_iff_ae_differentiableAt_memLp_integral`](../../GradientFlows/Ch1/VectorDerivative.lean#L105)
- [`GradientFlows.IsACp.ae_metricDeriv_eq_norm_deriv`](../../GradientFlows/Ch1/VectorDerivative.lean#L121)
- [`GradientFlows.metricDeriv_eq_of_hasDerivAt`](../../GradientFlows/Ch1/VectorDerivative.lean#L53)
- [`GradientFlows.IsACp.sub_eq_integral_deriv_of_ae_differentiable`](../../GradientFlows/Ch1/VectorDerivative.lean#L82)
- [`GradientFlows.IsACp.ae_differentiableAt_hilbert`](../../GradientFlows/Ch2/HilbertDerivative.lean#L383)
- [`GradientFlows.isACp_iff_ae_differentiableAt_memLp_integral_hilbert`](../../GradientFlows/Ch2/HilbertDerivative.lean#L439)
- [`GradientFlows.IsACp.ae_metricDeriv_eq_norm_deriv_hilbert`](../../GradientFlows/Ch2/HilbertDerivative.lean#L455)

### `AGS-1.1.4` — Lipschitz and arc-length reparametrisation

Lemma 1.1.4, p. 25, (1.1.7)–(1.1.10).

An `AC` curve of length `L` is, for every `ε > 0`, a Lipschitz curve composed with a strictly
increasing absolutely continuous time change onto `(0, L + ε(b − a))`, with an explicit speed
(1.1.8); and (`ε = 0`) a unit-speed curve on `[0, L]` composed with a non-decreasing time change.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-1.1.4L`

- [`GradientFlows.IsACp.exists_epsReparam`](../../GradientFlows/Ch1/Reparametrization.lean#L368)
- [`GradientFlows.epsArcLength`](../../GradientFlows/Ch1/Reparametrization.lean#L325)
- [`GradientFlows.epsArcLengthInv`](../../GradientFlows/Ch1/Reparametrization.lean#L329)
- [`GradientFlows.IsACp.exists_arcLength_reparam`](../../GradientFlows/Ch1/Reparametrization.lean#L219)

### `AGS-1.1.4L` — Length of an `AC^p` curve

implicit in Lemma 1.1.4, p. 25 ("with length `L := ∫_a^b |v'|`").

The variation of `v ∈ AC^p(I; X)` on `[s, t] ⊆ I` is `∫_s^t |v'|`. The book takes `∫|v'|` as the
length `L` in Lemma 1.1.4 without stating this.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.2`

- [`GradientFlows.IsACp.eVariationOn_eq`](../../GradientFlows/Ch1/Reparametrization.lean#L121)
- [`GradientFlows.IsACp.eVariationOn_le`](../../GradientFlows/Ch1/Reparametrization.lean#L108)
- [`GradientFlows.eVariationOn_le_integral`](../../GradientFlows/Ch1/Reparametrization.lean#L50)

### `AGS-1.2.1` — Strong upper gradients

Definition 1.2.1, p. 27, (1.2.3)–(1.2.4).

`g : X → [0, +∞]` is a strong upper gradient of `φ` if along every `AC` curve `g ∘ v` is Borel and
`φ(v(t)) − φ(v(s)) ≤ ∫_s^t g(v) |v'|`; consequence (1.2.4) when `g(v)|v'|` is integrable.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.1`, `AGS-1.1.2`

- [`GradientFlows.IsStrongUpperGradient`](../../GradientFlows/Ch1/UpperGradients.lean#L65)
- [`GradientFlows.IsStrongUpperGradient.sub_le_symm`](../../GradientFlows/Ch1/UpperGradients.lean#L170)
- [`GradientFlows.IsStrongUpperGradient.abs_sub_le`](../../GradientFlows/Ch1/UpperGradients.lean#L181)
- [`GradientFlows.IsStrongUpperGradient.isACp_comp`](../../GradientFlows/Ch1/UpperGradients.lean#L229)
- [`GradientFlows.IsStrongUpperGradient.ae_abs_deriv_le`](../../GradientFlows/Ch1/UpperGradients.lean#L272)
- [`GradientFlows.IsStrongUpperGradient.isWeakUpperGradient`](../../GradientFlows/Ch1/UpperGradients.lean#L307)

### `AGS-1.2.2` — Weak upper gradients

Definition 1.2.2, p. 27, (1.2.5). Finite pointwise variation (1.1.2) is Mathlib's

`g` is a weak upper gradient of `φ` if, along every `AC` curve with `g(v)|v'|` integrable and
`φ ∘ v` a.e. equal to a function `ϕ` of finite pointwise variation, `|ϕ'| ≤ g(v)|v'|` a.e.
where `g(v) < +∞`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.1`, `AGS-1.1.2`

- [`GradientFlows.IsWeakUpperGradient`](../../GradientFlows/Ch1/UpperGradients.lean#L76)
- [`GradientFlows.IsWeakUpperGradient.mono`](../../GradientFlows/Ch1/UpperGradients.lean#L411)
- [`GradientFlows.IsWeakUpperGradient.abs_sub_le_of_isACp`](../../GradientFlows/Ch1/UpperGradients.lean#L425)

### `AGS-1.2.4` — Local and global slopes

Definition 1.2.4, p. 27, (1.2.6).

`|∂φ|(v) = limsup_{w→v} (φ(v) − φ(w))⁺ / d(v, w)` and `l_φ(v) = sup_{w≠v} (φ(v) − φ(w))⁺ / d(v, w)`
for `v ∈ D(φ)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`EVIPaper.Sec2.metricSlope`](../../EVIPaper/Sec2/EVI.lean#L257)
- [`GradientFlows.globalSlope`](../../GradientFlows/Ch1/Slopes.lean#L48)
- [`GradientFlows.metricSlope_le_globalSlope`](../../GradientFlows/Ch1/Slopes.lean#L84)
- [`GradientFlows.toReal_sub_le_globalSlope_mul_dist`](../../GradientFlows/Ch1/Slopes.lean#L101)
- [`GradientFlows.lowerSemicontinuous_globalSlope`](../../GradientFlows/Ch1/Slopes.lean#L158)

### `AGS-1.2.5` — Slopes are upper gradients

Theorem 1.2.5, p. 28.

`|∂φ|` is a weak upper gradient of `φ`; if `φ` is lower semicontinuous, `l_φ` is a strong upper
gradient (and `l_φ` is lower semicontinuous).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-1.1.4`, `AGS-1.2.1`, `AGS-1.2.2`, `AGS-1.2.4`, `AGS-1.2.6`

**Errata** · `err:infty-zero`

- [`GradientFlows.isWeakUpperGradient_metricSlope`](../../GradientFlows/Ch1/SlopeUpperGradient.lean#L91)
- [`GradientFlows.le_slope_mul_of_tendsto`](../../GradientFlows/Ch1/SlopeUpperGradient.lean#L39)
- [`GradientFlows.lintegral_comp_monotone_ac`](../../GradientFlows/Ch1/ChangeOfVariables.lean#L47)
- [`GradientFlows.isStrongUpperGradient_globalSlope`](../../GradientFlows/Ch1/GlobalSlopeUpperGradient.lean#L338)
- [`GradientFlows.sub_le_lintegral_globalSlope_of_lipschitz`](../../GradientFlows/Ch1/GlobalSlopeUpperGradient.lean#L82)
- [`GradientFlows.frequently_mul_sub_lt`](../../GradientFlows/Ch1/GlobalSlopeUpperGradient.lean#L37)
- [`GradientFlows.lowerSemicontinuous_globalSlope`](../../GradientFlows/Ch1/Slopes.lean#L158)

### `AGS-1.2.6` — A Hajłasz-type criterion for `W^{1,1}`

Lemma 1.2.6, p. 29.

If `|ϕ(s) − ϕ(t)| ≤ (g(s) + g(t))|s − t|` off a null set, with `ϕ, g ∈ L¹` and `g ≥ 0`, then
`ϕ ∈ W^{1,1}` and `|ϕ'| ≤ 2g` a.e.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.exists_ac_rep_of_hajlasz`](../../GradientFlows/Ch1/Hajlasz.lean#L102)

### `AGS-1.3.2` — `p`-curves of maximal slope

Definition 1.3.2, p. 32, (1.3.13); `1/p + 1/q = 1`, `p ∈ (1, ∞)`.

A locally absolutely continuous `u` is a `p`-curve of maximal slope of `φ` for the upper
gradient `g` if `φ ∘ u` is a.e. equal to a non-increasing `ϕ` with
`ϕ'(t) ≤ −|u'|^p(t)/p − g(u(t))^q/q` a.e.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.2`

- [`GradientFlows.IsCurveOfMaximalSlope`](../../GradientFlows/Ch1/MaximalSlope.lean#L39)

### `AGS-1.3.3` — Equality and energy identity along curves of maximal slope

Remark 1.3.3, p. 32, (1.3.14)–(1.3.15).

For a weak upper gradient, `|u'|^p = g(u)^q = −ϕ'` a.e.; for a strong upper gradient,
`φ ∘ u` is locally absolutely continuous and the energy identity (1.3.15) holds.

Lean scope: Lean proves (1.3.14) and (1.3.15).

**Status** · accepted by Lean and independently reviewed. **Scope** · partial.

**Depends on** · `AGS-1.2.1`, `AGS-1.2.2`, `AGS-1.3.2`

- [`GradientFlows.ae_eq_of_maximalSlope`](../../GradientFlows/Ch1/MaximalSlope.lean#L69)
- [`GradientFlows.IsCurveOfMaximalSlope.ae_eq`](../../GradientFlows/Ch1/MaximalSlope.lean#L166)
- [`GradientFlows.IsCurveOfMaximalSlope.energy_identity`](../../GradientFlows/Ch1/MaximalSlope.lean#L235)

### `AGS-1.4.0` — Fréchet subdifferential and its minimal section

Section 1.4, pp. 33–34, (1.4.7)–(1.4.10).

For `φ : B → (−∞, +∞]` on a Banach space: the Fréchet subdifferential (1.4.7), the elements
of minimal norm `∂°φ(v)`, and `|∂φ|(v) ≤ ‖∂°φ(v)‖_*` (1.4.9); hence `‖∂°φ‖_*` is a weak upper
gradient (1.4.10).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.4`, `AGS-1.2.5`

- [`GradientFlows.frechetSubdiff`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L61)
- [`GradientFlows.subdiffNorm`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L69)
- [`GradientFlows.minimalSection`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L73)
- [`GradientFlows.metricSlope_le_subdiffNorm`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L289)
- [`GradientFlows.isWeakUpperGradient_subdiffNorm`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L264)

### `AGS-1.4.1` — Curves of maximal slope solve doubly nonlinear inclusions

Proposition 1.4.1, p. 34, (1.4.11)–(1.4.14); `J_p` is (1.4.6).

For a proper lsc `φ` with weakly-* closed subdifferentials and an a.e. differentiable
`u ∈ AC^p`: `u` is a `p`-curve of maximal slope for `‖∂°φ‖_*` iff `J_p(u') ∋ −∂°φ(u)` a.e. and
`φ ∘ u` is a.e. non-increasing; with a differentiable norm, `J_p(u') = −∂°φ(u)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.3.2`, `AGS-1.4.0`

- [`GradientFlows.dualityMap`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L57)
- [`GradientFlows.nonempty_minimalSection_of_isClosed_weakDual`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L190)
- [`GradientFlows.ae_chain_rule_frechetSubdiff`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L281)
- [`GradientFlows.IsCurveOfMaximalSlope.neg_minimalSection_subset_dualityMap`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L423)
- [`GradientFlows.IsCurveOfMaximalSlope.dualityMap_eq_neg_minimalSection`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L495)
- [`GradientFlows.isCurveOfMaximalSlope_of_neg_minimalSection_mem_dualityMap`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L518)

### `AGS-1.4.2` — Gradient flows in Hilbert spaces

Corollary 1.4.2, p. 35, (1.4.15).

In a Hilbert space a 2-curve of maximal slope solves `u' = −∂°φ(u)` a.e.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.1.3`, `AGS-1.4.1`

- [`GradientFlows.dualityMap_two_hilbert`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L562)
- [`GradientFlows.isClosed_frechetSubdiff_weakDual_hilbert`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L625)
- [`GradientFlows.IsCurveOfMaximalSlope.hilbert_gradient_flow`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L670)
- [`GradientFlows.IsCurveOfMaximalSlope.hilbert_gradient_flow_finDim`](../../GradientFlows/Ch1/DoublyNonlinear.lean#L690)
- [`GradientFlows.IsCurveOfMaximalSlope.hilbert_gradient_flow_unconditional`](../../GradientFlows/Ch2/HilbertDerivative.lean#L475)

### `AGS-1.4.4` — Slope and subdifferential of convex functions

Proposition 1.4.4, p. 35.

For convex lsc `φ` on a Banach space: the subdifferential is the convex one (1.4.16); its graph
is strong–weak-* closed, with convergence of energies (1.4.17); `|∂φ| = min ‖∂φ‖_* = l_φ`
(1.4.18)–(1.4.19); so `|∂φ|` is a strong upper gradient.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.4`, `AGS-1.2.5`, `AGS-1.4.0`

- [`GradientFlows.mem_frechetSubdiff_iff_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L297)
- [`GradientFlows.isClosed_frechetSubdiff_weakDual`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L358)
- [`GradientFlows.frechetSubdiff_graph_seqClosed`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L658)
- [`GradientFlows.metricSlope_eq_globalSlope_of_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L394)
- [`GradientFlows.metricSlope_eq_subdiffNorm_of_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L616)
- [`GradientFlows.nonempty_minimalSection_of_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L635)
- [`GradientFlows.isStrongUpperGradient_metricSlope_of_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L796)
- [`GradientFlows.isStrongUpperGradient_subdiffNorm_of_convex`](../../GradientFlows/Ch1/ConvexSubdiff.lean#L809)

### `AGS-1.4.5` — `C¹` perturbations of convex functions

Corollary 1.4.5, p. 36.

For `φ = φ₁ + φ₂` with `φ₁` convex lsc proper and `φ₂ ∈ C¹`: `∂φ = ∂φ₁ + Dφ₂`, (1.4.17) and
(1.4.18) hold, and `|∂φ|` is a strong upper gradient.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.5`, `AGS-1.4.4`

- [`GradientFlows.frechetSubdiff_add_hasFDerivAt`](../../GradientFlows/Ch1/C1Perturbation.lean#L123)
- [`GradientFlows.metricSlope_add_c1_eq_subdiffNorm`](../../GradientFlows/Ch1/C1Perturbation.lean#L303)
- [`GradientFlows.nonempty_minimalSection_add_hasFDerivAt`](../../GradientFlows/Ch1/C1Perturbation.lean#L276)
- [`GradientFlows.frechetSubdiff_add_c1_graph_seqClosed`](../../GradientFlows/Ch1/C1Perturbation.lean#L320)
- [`GradientFlows.lowerSemicontinuous_metricSlope_add_c1`](../../GradientFlows/Ch1/C1Perturbation.lean#L456)
- [`GradientFlows.isStrongUpperGradient_metricSlope_add_c1`](../../GradientFlows/Ch1/C1Perturbation.lean#L711)
- [`GradientFlows.isStrongUpperGradient_subdiffNorm_add_c1`](../../GradientFlows/Ch1/C1Perturbation.lean#L964)

### `AGS-1.4.6` — Upper chain rule in Banach spaces

Remark 1.4.6, p. 37, (1.4.21).

For `φ` as in `AGS-1.4.5` and `v ∈ AC` with `‖∂°φ(v)‖_* |v'| ∈ L¹`, `φ ∘ v` is absolutely
continuous and `|(φ ∘ v)'| ≤ ‖∂°φ(v)‖_* |v'|` a.e. (with equality-type chain rule under
the Radon–Nikodým property).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-1.2.1`, `AGS-1.4.5`

**Errata** · `err:empty-subdiff`

- [`GradientFlows.upperChainRule_convex`](../../GradientFlows/Ch1/UpperChainRule.lean#L70)
- [`GradientFlows.upperChainRule_add_c1`](../../GradientFlows/Ch1/UpperChainRule.lean#L122)
- [`GradientFlows.chainRule_convex`](../../GradientFlows/Ch1/UpperChainRule.lean#L83)
- [`GradientFlows.chainRule_add_c1`](../../GradientFlows/Ch1/UpperChainRule.lean#L136)
- [`GradientFlows.chainRule_convex_finDim`](../../GradientFlows/Ch1/UpperChainRule.lean#L94)
- [`GradientFlows.chainRule_of_isStrongUpperGradient`](../../GradientFlows/Ch1/UpperChainRule.lean#L43)
