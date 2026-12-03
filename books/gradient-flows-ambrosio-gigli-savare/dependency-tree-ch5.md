# Chapter 5

### `AGS-5.0.1` — Support (5.0.1) and Borel σ-algebra of products (5.0.2)

pp. 105–106, (5.0.1)–(5.0.2).

`supp μ` is the set of points all of whose neighbourhoods have positive measure; it is closed, and
in a separable metric space `μ(X \ supp μ) = 0`. For separable metric `X₁, …, X_k` the Borel σ-algebra
of the product is the product σ-algebra (Mathlib: `Prod.borelSpace`, `Pi.borelSpace` under second
countability).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- `MeasureTheory.Measure.support`
- `MeasureTheory.Measure.mem_support_iff_forall`
- `MeasureTheory.Measure.isClosed_support`
- `MeasureTheory.Measure.support_mem_ae`
- `MeasureTheory.Measure.measure_compl_support`
- `MeasureTheory.Measure.nonempty_support`
- `Prod.borelSpace`
- `Pi.borelSpace`

### `AGS-5.1.0` — Narrow convergence and countable test families (5.1.1)–(5.1.5)

pp. 106–107, (5.1.1)–(5.1.5).

(5.1.1) is the topology of `ProbabilityMeasure X`. If a family `C₀` approximates every `f` of a
family `C` with uniformly dense span from below and above in integral (5.1.2a,b), convergence on `C₀`
gives narrow convergence (5.1.3). Bounded Lipschitz functions qualify, via the inf-convolutions
`f_k(x) = inf_y f(y) + k d(x,y)` (5.1.4); and the countable family `C₀` built from
`min (q₁ + q₂ d(x,y)) k`, `y` in a countable dense set, closed under finite minima and rational
multiples (5.1.5a–c), already suffices.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Errata** · `err:ch5-test-normalization`

- [`GradientFlows.tendsto_of_forall_approx`](../../GradientFlows/Ch5/NarrowTests.lean#L56)
- [`GradientFlows.infConv`](../../GradientFlows/Ch5/NarrowTests.lean#L133)
- [`GradientFlows.infConv_le`](../../GradientFlows/Ch5/NarrowTests.lean#L142)
- [`GradientFlows.le_infConv`](../../GradientFlows/Ch5/NarrowTests.lean#L146)
- [`GradientFlows.lipschitzWith_infConv`](../../GradientFlows/Ch5/NarrowTests.lean#L151)
- [`GradientFlows.infConv_mono`](../../GradientFlows/Ch5/NarrowTests.lean#L164)
- [`GradientFlows.tendsto_infConv`](../../GradientFlows/Ch5/NarrowTests.lean#L171)
- [`GradientFlows.exists_lipschitz_le_integral_add`](../../GradientFlows/Ch5/NarrowTests.lean#L226)
- [`GradientFlows.exists_lipschitz_ge_integral_sub`](../../GradientFlows/Ch5/NarrowTests.lean#L237)
- [`GradientFlows.tendsto_of_forall_lipschitz`](../../GradientFlows/Ch5/NarrowTests.lean#L247)
- [`GradientFlows.exists_countable_lipschitz_approx`](../../GradientFlows/Ch5/NarrowTests.lean#L389)
- [`GradientFlows.exists_countable_tests`](../../GradientFlows/Ch5/NarrowTests.lean#L407)
- [`GradientFlows.coneMax`](../../GradientFlows/Ch5/NarrowTests.lean#L279)
- [`GradientFlows.strict_bounds_of_mem_normalized_finiteConeTests`](../../GradientFlows/Ch5/TestNormalization.lean#L152)
- [`GradientFlows.exists_mem_finiteConeTests_value_neg_two`](../../GradientFlows/Ch5/TestNormalization.lean#L183)
- [`GradientFlows.rationalTestMultiples_finiteConeTests_eq`](../../GradientFlows/Ch5/TestNormalization.lean#L122)
- [`GradientFlows.finiteConeTests_countable`](../../GradientFlows/Ch5/TestNormalization.lean#L196)
- [`GradientFlows.exists_normalized_cone_ge_integral_sub`](../../GradientFlows/Ch5/TestNormalization.lean#L320)
- [`GradientFlows.exists_normalized_cone_le_integral_add`](../../GradientFlows/Ch5/TestNormalization.lean#L330)
- [`GradientFlows.tendsto_iff_forall_normalized_finiteConeTests`](../../GradientFlows/Ch5/TestNormalization.lean#L344)

### `AGS-5.1.1` — Remarks 5.1.1–5.1.2: metrizability, convex hulls, separability

pp. 107–108, Remarks 5.1.1–5.1.2, (5.1.6)–(5.1.7).

Narrow convergence is induced by a distance, e.g. `δ(μ,ν) = Σ 2⁻ᵏ |∫f_k dμ − ∫f_k dν|` over an
enumeration of `C₁` (5.1.6); so sequences characterise the topology. Closed convex hull of
`K ⊂ P(X)` by the Hahn–Banach test (5.1.7); hence rational convex combinations of Dirac masses at a
countable dense set are narrowly dense, and `P(X)` is separable.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.0`

- [`GradientFlows.exists_isEmbedding_integrals`](../../GradientFlows/Ch5/NarrowTests.lean#L431)
- [`GradientFlows.secondCountableTopology_probabilityMeasure`](../../GradientFlows/Ch5/NarrowTests.lean#L461)
- [`GradientFlows.separableSpace_probabilityMeasure`](../../GradientFlows/Ch5/NarrowTests.lean#L467)
- [`GradientFlows.mem_closure_convexCombinations_iff`](../../GradientFlows/Ch5/ConvexHull.lean#L103)
- [`GradientFlows.exists_eq_sum_of_strongDual`](../../GradientFlows/Ch5/ConvexHull.lean#L37)
- [`GradientFlows.narrowTestDistance`](../../GradientFlows/Ch5/TestDistance.lean#L23)
- [`GradientFlows.exists_metricSpace_of_enumeration_finiteConeTests`](../../GradientFlows/Ch5/TestDistance.lean#L125)
- [`GradientFlows.isEmbedding_probabilityWeakDual`](../../GradientFlows/Ch5/ProbabilityDual.lean#L61)
- [`GradientFlows.probabilityWeakDual_norm_le_one`](../../GradientFlows/Ch5/ProbabilityDual.lean#L39)
- [`GradientFlows.convex_range_probabilityWeakDual`](../../GradientFlows/Ch5/ProbabilityDual.lean#L45)
- [`GradientFlows.dense_rationalConvexCombinations_diracProba`](../../GradientFlows/Ch5/RationalDirac.lean#L107)
- [`GradientFlows.countable_rationalConvexCombinations`](../../GradientFlows/Ch5/RationalDirac.lean#L60)

### `AGS-5.1.3` — Theorem 5.1.3 (Prokhorov)

p. 108, Theorem 5.1.3, (5.1.8).

Tight ⇒ relatively compact in `P(X)`; on a Polish space, relatively compact ⇒ tight.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.isCompact_closure_of_isTight`](../../GradientFlows/Ch5/Tightness.lean#L50)
- [`GradientFlows.isTight_of_isCompact_closure`](../../GradientFlows/Ch5/Tightness.lean#L57)

### `AGS-5.1.4` — Definition 5.1.4 (Radon spaces), (5.1.9)–(5.1.11)

p. 108, Definition 5.1.4, (5.1.9)–(5.1.11).

`RadonSpace X`; Polish ⇒ Radon (Ulam); every measure on a Radon space is tight. For a sequence of
tight measures, (5.1.8) ⇔ (5.1.10a) ⇔ (5.1.10b). Le Cam (5.1.11): in a Radon separable metric space
every narrowly convergent sequence is tight.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.3`

- [`GradientFlows.RadonSpace`](../../GradientFlows/Ch5/Tightness.lean#L73)
- [`GradientFlows.radonSpace_of_polishSpace`](../../GradientFlows/Ch5/Tightness.lean#L77)
- [`GradientFlows.RadonSpace.isTight`](../../GradientFlows/Ch5/Tightness.lean#L83)
- [`GradientFlows.isTightMeasureSet_range_iff_limsup`](../../GradientFlows/Ch5/Tightness.lean#L310)
- [`GradientFlows.isTightMeasureSet_range_iff_iInf_limsup`](../../GradientFlows/Ch5/Tightness.lean#L362)
- [`GradientFlows.isTightMeasureSet_range_iff_iSup_liminf`](../../GradientFlows/Ch5/Tightness.lean#L377)
- [`GradientFlows.isTightMeasureSet_range_of_tendsto`](../../GradientFlows/Ch5/Tightness.lean#L147)
- [`GradientFlows.RadonSpace.isTightMeasureSet_range_of_tendsto`](../../GradientFlows/Ch5/Tightness.lean#L211)
- [`GradientFlows.isCompact_union_iUnion_of_eventually_subset_thickening`](../../GradientFlows/Ch5/Tightness.lean#L99)
- [`GradientFlows.exists_isCompact_subset_measure_diff_le`](../../GradientFlows/Ch5/Tightness.lean#L128)

### `AGS-5.1.5` — Remark 5.1.5: integral criterion for tightness

pp. 108–109, Remark 5.1.5, (5.1.12)–(5.1.13).

`K` is tight iff there is `ϕ : X → [0, ∞]` with compact sublevels and `sup_{μ∈K} ∫ϕ dμ < ∞`
(5.1.12); the construction (5.1.13) `ϕ = Σ_n χ_{X∖K_n}` with summable `ε_n`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.isTightMeasureSet_iff_exists_lintegral_le`](../../GradientFlows/Ch5/Tightness.lean#L227)
- [`GradientFlows.isTightMeasureSet_of_lintegral_rpow_le`](../../GradientFlows/Ch5/Tightness.lean#L341)

### `AGS-5.1.6` — Remark 5.1.6: distributional convergence in `ℝᵈ` implies narrow convergence

p. 109, Remark 5.1.6, (5.1.14).

Convergence against all `C_c^∞(ℝᵈ)` test functions of probability measures (to a probability
measure) implies tightness and narrow convergence.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.3`

- [`GradientFlows.tendsto_probabilityMeasure_iff_forall_testFunction`](../../GradientFlows/Ch5/DistributionalConvergence.lean#L44)
- [`GradientFlows.tight_and_tendsto_of_forall_testFunction`](../../GradientFlows/Ch5/DistributionalConvergence.lean#L81)

### `AGS-5.1.15` — Lower semicontinuity of integrals, uniform integrability, `P_p` (5.1.15)–(5.1.22)

pp. 109–110, (5.1.15)–(5.1.22).

(5.1.15): `liminf ∫g dμ_n ≥ ∫g dμ` for `g` l.s.c. and bounded below; the portmanteau consequences
(5.1.16)–(5.1.17). Definitions: uniform integrability of `g` w.r.t. `K` (5.1.18); uniformly
integrable `p`-moments (5.1.19), independent of the base point; (5.1.20) a bounded higher moment
implies it; `p`-growth (5.1.21); `P_p(X)` (5.1.22), independent of the base point. In `ℝᵈ`, (5.1.20)
implies tightness.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.0`

- [`GradientFlows.lintegral_le_liminf_of_lowerSemicontinuous`](../../GradientFlows/Ch5/UnifIntegrable.lean#L117)
- [`GradientFlows.lintegral_le_liminf_of_forall_isOpen`](../../GradientFlows/Ch5/UnifIntegrable.lean#L72)
- [`GradientFlows.limsup_lintegral_le_of_upperSemicontinuous`](../../GradientFlows/Ch5/UnifIntegrable.lean#L126)
- `MeasureTheory.ProbabilityMeasure.le_liminf_measure_open_of_tendsto`
- `MeasureTheory.ProbabilityMeasure.limsup_measure_closed_le_of_tendsto`
- [`GradientFlows.UnifIntegrableWRT`](../../GradientFlows/Ch5/UnifIntegrable.lean#L186)
- [`GradientFlows.HasUnifIntegrableMoments`](../../GradientFlows/Ch5/UnifIntegrable.lean#L236)
- [`GradientFlows.HasFiniteMoment`](../../GradientFlows/Ch5/UnifIntegrable.lean#L241)
- [`GradientFlows.HasUnifIntegrableMoments.of_basePoint`](../../GradientFlows/Ch5/UnifIntegrable.lean#L607)
- [`GradientFlows.HasFiniteMoment.lintegral_lt_top`](../../GradientFlows/Ch5/UnifIntegrable.lean#L724)
- [`GradientFlows.hasUnifIntegrableMoments_of_lintegral_le`](../../GradientFlows/Ch5/UnifIntegrable.lean#L684)

### `AGS-5.1.7` — Lemma 5.1.7: limits with unbounded integrands

pp. 110–111, Lemma 5.1.7, (5.1.23)–(5.1.24).

Narrow convergence plus uniform integrability of `|f|`, `g⁻` gives (5.1.23a) for l.s.c. `g` and
(5.1.23b) for continuous `f`. Converse: a continuous `f ≥ 0` with `limsup ∫f dμ_n ≤ ∫f dμ < ∞` is
uniformly integrable w.r.t. `{μ_n}` (5.1.24). Corollary: `{μ_n}` has uniformly integrable `p`-moments
iff (5.1.1) holds for every continuous `f` of `p`-growth.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.15`

**Errata** · `err:ch5-5123a-finite`

- [`GradientFlows.erealIntegral`](../../GradientFlows/Ch5/UnifIntegrable.lean#L249)
- [`GradientFlows.erealIntegral_le_liminf`](../../GradientFlows/Ch5/UnifIntegrable.lean#L325)
- [`GradientFlows.tendsto_integral_of_unifIntegrableWRT`](../../GradientFlows/Ch5/UnifIntegrable.lean#L371)
- [`GradientFlows.unifIntegrableWRT_of_limsup_le`](../../GradientFlows/Ch5/UnifIntegrable.lean#L452)
- [`GradientFlows.hasUnifIntegrableMoments_iff_tendsto`](../../GradientFlows/Ch5/UnifIntegrable.lean#L623)

### `AGS-5.1.8` — Proposition 5.1.8 and Corollary 5.1.9: supports and Dirac masses

p. 112, Proposition 5.1.8, Corollary 5.1.9.

`supp μ ⊂ K-liminf supp μ_n` (5.1.25). `x_n → x` iff `δ_{x_n} → δ_x` narrowly, and a narrow limit of
Dirac masses is a Dirac mass.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.0.1`, `AGS-5.1.15`

- [`GradientFlows.exists_tendsto_mem_support`](../../GradientFlows/Ch5/Supports.lean#L33)
- [`GradientFlows.tendsto_diracProba_iff`](../../GradientFlows/Ch5/Supports.lean#L85)
- [`GradientFlows.exists_eq_diracProba_of_tendsto`](../../GradientFlows/Ch5/Supports.lean#L92)
- [`GradientFlows.dist_eq_zero_of_mem_support_dirac`](../../GradientFlows/Ch5/Supports.lean#L72)

### `AGS-5.1.10` — Proposition 5.1.10: integrands continuous on large closed sets

pp. 112–113, Proposition 5.1.10.

Borel `f, g` with `|f|`, `g⁻` uniformly integrable, and for each `ε` a closed `A` with `f|_A`
continuous, `g|_A` l.s.c. and `limsup μ_n(X∖A) < ε` (5.1.26): then (5.1.1) and (5.1.15) hold.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.7`

**Errata** · `err:ch5-5123a-finite`

- [`GradientFlows.lintegral_le_liminf_of_lowerSemicontinuousOn`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L94)
- [`GradientFlows.limsup_lintegral_le_of_upperSemicontinuousOn`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L151)
- [`GradientFlows.erealIntegral_le_liminf_of_lowerSemicontinuousOn`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L228)
- [`GradientFlows.tendsto_integral_of_continuousOn`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L250)
- [`GradientFlows.tendsto_erealIntegral_of_continuousOn`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L338)
- [`GradientFlows.lowerSemicontinuous_piecewise_min`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L36)
- [`GradientFlows.upperSemicontinuous_indicator_min`](../../GradientFlows/Ch5/ClosedSetLimits.lean#L62)

### `AGS-5.1.11` — The weak norm (5.1.27) and cylindrical functions (Definition 5.1.11)

pp. 113–114, (5.1.27)–(5.1.30), Definition 5.1.11.

For a separable Hilbert space with orthonormal basis `(e_n)`, `‖x‖² = Σ n⁻² ⟨x, e_n⟩²` (5.1.27):
a continuous norm whose topology agrees with the weak topology on bounded sets; same Borel sets.
`Π_d(X)`, the adjoint `π*`, (5.1.30); `Cyl(X) = {ψ ∘ π : π ∈ Π_d(X), ψ ∈ C_c^∞(ℝᵈ)}`, Lipschitz,
Fréchet differentiable with `∇ϕ = π* ∘ ∇ψ ∘ π`, weakly continuous.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Errata** · `err:ch5-5127-weak-top`, `err:ch5-5111-cyl-fin-dim`

- [`GradientFlows.WeakNormData`](../../GradientFlows/Ch5/WeakHilbert.lean#L73)
- [`GradientFlows.WeakNormData.standard`](../../GradientFlows/Ch5/WeakHilbert.lean#L86)
- [`GradientFlows.WeakNormSpace`](../../GradientFlows/Ch5/WeakHilbert.lean#L240)
- [`GradientFlows.WeakNormData.homeomorphOn_of_isBounded`](../../GradientFlows/Ch5/WeakHilbert.lean#L715)
- [`GradientFlows.WeakNormData.borel_eq_strong`](../../GradientFlows/Ch5/WeakHilbert.lean#L833)
- [`GradientFlows.OrthonormalProj`](../../GradientFlows/Ch5/WeakHilbert.lean#L881)
- [`GradientFlows.CylindricalFun`](../../GradientFlows/Ch5/WeakHilbert.lean#L1098)
- [`GradientFlows.CylindricalFun.gradient_eq`](../../GradientFlows/Ch5/WeakHilbert.lean#L1176)

### `AGS-5.1.12` — Lemma 5.1.12: weak tightness in Hilbert spaces

pp. 114–115, Lemma 5.1.12.

(a) weakly compact ⇒ compact for `‖·‖`; (b) weakly l.s.c. `g` with `g → ∞` at infinity is l.s.c. with
compact sublevels for `‖·‖`; (c) weak tightness (5.1.32) ⇒ tight and relatively compact in `P(X_w)`;
(d) under (5.1.32), (5.1.33a,b) for integrands weakly (semi)continuous on bounded sets; (e) (5.1.32) ⇔
an integral bound (5.1.34); (f) under (5.1.32), narrow convergence in `P(X_w)` ⇔ convergence against
`Cyl(X)` (5.1.35).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.10`, `AGS-5.1.11`, `AGS-5.1.3`, `AGS-5.1.5`, `AGS-5.1.6`

- [`GradientFlows.IsWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L61)
- [`GradientFlows.WeakNormData.isCompact_sublevel_weakNorm`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L213)
- [`GradientFlows.WeakNormData.lowerSemicontinuous_weakNorm_of_coercive`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L255)
- [`GradientFlows.WeakNormData.isTightMeasureSet_of_isWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L361)
- [`GradientFlows.WeakNormData.isCompact_closure_of_isWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L383)
- [`GradientFlows.WeakNormData.erealIntegral_le_liminf_of_isWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L493)
- [`GradientFlows.WeakNormData.tendsto_integral_of_isWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L589)
- [`GradientFlows.WeakNormData.tendsto_erealIntegral_of_isWeaklyTight`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L623)
- [`GradientFlows.isWeaklyTight_iff_exists_lintegral_le`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L72)
- [`GradientFlows.WeakNormData.tendsto_weakNormProb_iff_forall_cylindrical`](../../GradientFlows/Ch5/WeakHilbertConvergence.lean#L770)

### `AGS-5.1.13` — Theorem 5.1.13: weak narrow convergence plus moment convergence is strong

pp. 115–117, Theorem 5.1.13, (5.1.37)–(5.1.43).

With `j` continuous, strictly increasing, onto `[0, ∞)`: `μ_n → μ` in `P(X_w)` and
`∫ j(|x|) dμ_n → ∫ j(|x|) dμ < ∞` imply `μ_n → μ` in `P(X)`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.0`, `AGS-5.1.12`

**Errata** · `err:ch5-5113-trunc-const`

- [`GradientFlows.unifIntegrableWRT_of_limsup_le_lsc`](../../GradientFlows/Ch5/StrongHilbertConvergence.lean#L43)
- [`GradientFlows.WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_j`](../../GradientFlows/Ch5/StrongHilbertConvergence.lean#L270)
- [`GradientFlows.WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_moment`](../../GradientFlows/Ch5/StrongHilbertConvergence.lean#L1138)
- [`GradientFlows.WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_lintegral_j`](../../GradientFlows/Ch5/StrongHilbertConvergence.lean#L1107)

### `AGS-5.2.0` — Push-forward (5.2.1)–(5.2.6)

p. 118, (5.2.1)–(5.2.6).

Change of variables (5.2.2); absolute continuity is preserved (5.2.3); composition (5.2.4); a
continuous `r` gives a narrowly continuous `r#` (5.2.5); `r(supp μ) ⊂ supp r#μ = cl r(supp μ)` (5.2.6).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.0.1`

- [`GradientFlows.integral_pushForward`](../../GradientFlows/Ch5/PushForward.lean#L26)
- [`GradientFlows.absolutelyContinuous_pushForward`](../../GradientFlows/Ch5/PushForward.lean#L32)
- [`GradientFlows.pushForward_comp`](../../GradientFlows/Ch5/PushForward.lean#L38)
- [`GradientFlows.support_pushForward_eq_closure_image`](../../GradientFlows/Ch5/PushForward.lean#L45)
- `MeasureTheory.ProbabilityMeasure.map_apply'`
- `MeasureTheory.ProbabilityMeasure.continuous_map`

### `AGS-5.2.1` — Lemma 5.2.1: push-forward by locally uniformly convergent maps

p. 118, Lemma 5.2.1.

Borel `r_n → r` uniformly on compact sets, `r` continuous, `(μ_n)` tight and narrowly convergent to
`μ`: then `(r_n)#μ_n → r#μ` narrowly.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.2.0`

- [`GradientFlows.tendsto_pushForward_of_tendstoUniformlyOn_compact`](../../GradientFlows/Ch5/PushForward.lean#L62)

### `AGS-5.2.2` — Lemma 5.2.2 (tightness criterion), marginals and plans (5.2.7)–(5.2.13)

pp. 119–120, Lemma 5.2.2, (5.2.7)–(5.2.13).

If `r = r¹ × … × rᴺ` is proper and each `rⁱ#K` is tight, then `K` is tight. Projections `πⁱ`, `πⁱʲ`
(5.2.9), marginals (5.2.10), multiple plans `Γ(μ¹,…,μᴺ)` (5.2.11), `Γ = {μ¹ × μ²}` when one marginal
is Dirac (5.2.12), plans induced by maps (5.2.13), the inverse plan.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.2.0`

**Errata** · `err:ch5-measurable-graph`

- [`GradientFlows.isTightMeasureSet_of_proper_marginals`](../../GradientFlows/Ch5/PlanTightness.lean#L29)
- [`GradientFlows.transportPlans`](../../GradientFlows/Ch5/Plans.lean#L25)
- [`GradientFlows.multiplePlans`](../../GradientFlows/Ch5/Plans.lean#L97)
- [`GradientFlows.graphPlan`](../../GradientFlows/Ch5/Plans.lean#L35)
- [`GradientFlows.pairMarginal_mem_transportPlans`](../../GradientFlows/Ch5/Plans.lean#L101)
- [`GradientFlows.swap_mem_transportPlans`](../../GradientFlows/Ch5/Plans.lean#L44)
- [`GradientFlows.graphPlan_mem_transportPlans`](../../GradientFlows/Ch5/Plans.lean#L38)
- [`GradientFlows.eq_prod_of_fst_eq_dirac`](../../GradientFlows/Ch5/Plans.lean#L87)
- [`GradientFlows.eq_prod_of_snd_eq_dirac`](../../GradientFlows/Ch5/Plans.lean#L75)
- [`GradientFlows.eq_graphPlan_of_ae`](../../GradientFlows/Ch5/Plans.lean#L50)
- [`GradientFlows.exists_eq_graphPlan_of_measurableSet`](../../GradientFlows/Ch5/Plans.lean#L62)
- [`GradientFlows.exists_eq_graphPlan_of_disintegration`](../../GradientFlows/Ch5/MeasurableGraph.lean#L28)
- [`GradientFlows.exists_eq_graphPlan_of_tight_snd`](../../GradientFlows/Ch5/MeasurableGraph.lean#L66)
- [`GradientFlows.exists_eq_graphPlan_of_standardBorel_snd`](../../GradientFlows/Ch5/MeasurableGraph.lean#L74)
- [`GradientFlows.nullMeasurableSet_image_of_ae_rightInverse`](../../GradientFlows/Ch5/MeasurableGraph.lean#L84)

### `AGS-5.2.3` — Remark 5.2.3: compactness of `Γ` and uniform integrability

p. 120, Remark 5.2.3.

On Radon spaces `Γ(μ¹,…,μᴺ)` is nonempty and compact; with (5.2.14), `Σ gᵢ(xᵢ)` is uniformly
integrable w.r.t. `Γ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.3`, `AGS-5.1.4`, `AGS-5.2.2`

- [`GradientFlows.multiplePlans_nonempty`](../../GradientFlows/Ch5/Plans.lean#L110)
- [`GradientFlows.isTightMeasureSet_multiplePlans`](../../GradientFlows/Ch5/PlanTightness.lean#L46)
- [`GradientFlows.isClosed_multiplePlans`](../../GradientFlows/Ch5/PlanTightness.lean#L57)
- [`GradientFlows.isCompact_multiplePlans`](../../GradientFlows/Ch5/PlanTightness.lean#L65)
- [`GradientFlows.unifIntegrableWRT_sum_multiplePlans`](../../GradientFlows/Ch5/PlanIntegrability.lean#L97)
- [`GradientFlows.UnifIntegrableWRT.add`](../../GradientFlows/Ch5/PlanIntegrability.lean#L24)
- [`GradientFlows.transportPlans_nonempty`](../../GradientFlows/Ch5/Plans.lean#L30)
- [`GradientFlows.isCompact_transportPlans`](../../GradientFlows/Ch5/PlanTightness.lean#L78)
- [`GradientFlows.unifIntegrableWRT_add_transportPlans`](../../GradientFlows/Ch5/PlanIntegrability.lean#L79)
- [`GradientFlows.multiplePlans_nonempty_isCompact_of_radon`](../../GradientFlows/Ch5/RadonPlans.lean#L23)

### `AGS-5.2.4` — Lemma 5.2.4: convergence of `∫⟨x₁,x₂⟩`

pp. 120–121, Lemma 5.2.4.

In a separable Hilbert space, `μ_n → μ` in `P(X × X_ϖ)` (first factor strong, second with the weak norm
(5.1.27); checked against the PDF, p. 120) with bounded `p`/`q` moments (5.2.15) and one marginal family
with uniformly integrable moments: `∫⟨x₁,x₂⟩ dμ_n → ∫⟨x₁,x₂⟩ dμ`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.10`, `AGS-5.1.12`, `AGS-5.1.15`

- [`GradientFlows.WeakNormData.tendsto_integral_inner`](../../GradientFlows/Ch5/InnerProductLimits.lean#L200)
- [`GradientFlows.UnifIntegrableWRT.of_forall_le_mul_add`](../../GradientFlows/Ch5/InnerProductLimits.lean#L46)
- [`GradientFlows.exists_mul_le_mul_rpow_add_mul_rpow`](../../GradientFlows/Ch5/InnerProductLimits.lean#L121)
- [`GradientFlows.unifIntegrableWRT_mul`](../../GradientFlows/Ch5/InnerProductLimits.lean#L131)
- [`GradientFlows.WeakNormData.continuousOn_inner`](../../GradientFlows/Ch5/InnerProductLimits.lean#L153)

### `AGS-5.3.0` — Borel measure-valued maps (5.3.1) and `∫ μ_x dν`

p. 121, (5.3.1).

A Borel family `x ↦ μ_x` (Borel on Borel sets ⇔ on open sets), measurability of `x ↦ ∫ f(x,y) dμ_x`,
and the measure `∫ μ_x dν(x)` on `X × Y`. In Mathlib: a Markov kernel and `Measure.compProd`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.measurable_measureFamily_iff_isOpen`](../../GradientFlows/Ch5/Disintegration.lean#L34)
- [`GradientFlows.measurable_lintegral_measureFamily`](../../GradientFlows/Ch5/Disintegration.lean#L42)
- [`GradientFlows.measurable_integral_measureFamily`](../../GradientFlows/Ch5/Disintegration.lean#L47)
- [`GradientFlows.eq_compProd_iff_lintegral`](../../GradientFlows/Ch5/Disintegration.lean#L53)
- [`GradientFlows.existsUnique_compProd_probability`](../../GradientFlows/Ch5/Disintegration.lean#L64)

### `AGS-5.3.1` — Theorem 5.3.1 (disintegration)

p. 121, Theorem 5.3.1, (5.3.2)–(5.3.3).

On Radon separable metric spaces `𝐗, X`, for Borel `π` and `ν = π#μ`, a `ν`-a.e. unique Borel family
`μ_x` concentrated on `π⁻¹(x)` with (5.3.3). The product case `μ = ∫ μ_{x₁} dμ¹`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.4`, `AGS-5.3.0`

- [`GradientFlows.exists_disintegration_prod`](../../GradientFlows/Ch5/Disintegration.lean#L94)
- [`GradientFlows.ae_eq_disintegration_prod`](../../GradientFlows/Ch5/Disintegration.lean#L125)
- [`GradientFlows.IsDisintegration`](../../GradientFlows/Ch5/Disintegration.lean#L137)
- [`GradientFlows.isDisintegration_iff_compProd`](../../GradientFlows/Ch5/Disintegration.lean#L144)
- [`GradientFlows.IsDisintegration.ae_eq`](../../GradientFlows/Ch5/Disintegration.lean#L180)
- [`GradientFlows.exists_disintegration`](../../GradientFlows/Ch5/Disintegration.lean#L189)
- [`GradientFlows.exists_disintegration_of_innerRegular`](../../GradientFlows/Ch5/Disintegration.lean#L201)
- [`GradientFlows.RadonSpace.exists_unique_disintegration`](../../GradientFlows/Ch5/RadonPlans.lean#L30)

### `AGS-5.3.2` — Lemma 5.3.2 and Remark 5.3.3: gluing and composition of plans

pp. 122–123, Lemma 5.3.2, Remark 5.3.3.

Given `γ¹²`, `γ¹³` with the same first marginal there is `μ` on `X₁×X₂×X₃` with these
two-dimensional marginals (5.3.4), characterised fibrewise by (5.3.5); unique if one plan is induced
by a map. Composition `γ²³ ∘ γ¹²` (5.3.6)–(5.3.7), which is induced by `r²³ ∘ r¹²` for map-induced plans.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.2.2`, `AGS-5.3.1`

**Errata** · `err:ch5-gluing-uniqueness`

- [`GradientFlows.exists_commonSourceGluing_of_tight`](../../GradientFlows/Ch5/Gluing.lean#L212)
- [`GradientFlows.isCommonSourceGluing_iff_ae`](../../GradientFlows/Ch5/Gluing.lean#L47)
- [`GradientFlows.eq_commonSourceGluing_of_ae_dirac`](../../GradientFlows/Ch5/Gluing.lean#L59)
- [`GradientFlows.exists_adjacentGluing_iff_of_tight`](../../GradientFlows/Ch5/Gluing.lean#L231)
- [`GradientFlows.composePlans_mem_transportPlans`](../../GradientFlows/Ch5/Gluing.lean#L272)
- [`GradientFlows.composePlans_eq_of_disintegrations`](../../GradientFlows/Ch5/Gluing.lean#L279)
- [`GradientFlows.integral_composition_of_kernels`](../../GradientFlows/Ch5/Gluing.lean#L139)
- [`GradientFlows.composePlans_eq_graphPlan`](../../GradientFlows/Ch5/Gluing.lean#L288)
- [`GradientFlows.RadonSpace.exists_commonSourceGluing`](../../GradientFlows/Ch5/RadonPlans.lean#L39)

### `AGS-5.3.4` — Lemma 5.3.4: gluing countably many plans

p. 124, Lemma 5.3.4.

For Radon `X_i`, plans `α^{i,i+1} ∈ Γ(μⁱ, μⁱ⁺¹)` and `β^{1i} ∈ Γ(μ¹, μⁱ)`, measures `μ, ν` on `Π_i X_i`
with these marginals (5.3.8).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.3.2`

**Errata** · `err:ch5-gluing-diagonal`

- [`GradientFlows.exists_gluing_of_kernels`](../../GradientFlows/Ch5/CountableGluing.lean#L42)
- [`GradientFlows.exists_gluing_of_tight`](../../GradientFlows/Ch5/CountableGluing.lean#L103)
- [`GradientFlows.exists_countable_gluings_of_tight`](../../GradientFlows/Ch5/CountableGluing.lean#L117)
- [`GradientFlows.map_diagonal_eval`](../../GradientFlows/Ch5/CountableGluing.lean#L78)
- [`GradientFlows.exists_countable_gluings_of_radon`](../../GradientFlows/Ch5/RadonPlans.lean#L47)

### `AGS-5.4.0` — Convergence in measure, `L^p(μ; Y)`, vector integrals (5.4.1)–(5.4.7)

pp. 124–125, (5.4.1)–(5.4.7).

(5.4.1) measurability of product maps; convergence in measure (5.4.2); `L^p(μ;Y)` with distance
(5.4.4), complete iff `Y` is complete; in a Hilbert space the Bochner integral, (5.4.6), Jensen (5.4.7).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Errata** · `err:ch5-metric-lp`

- [`GradientFlows.measurable_and_aemeasurable_pi_iff`](../../GradientFlows/Ch5/MapConvergence.lean#L27)
- [`GradientFlows.tendstoInMeasure_iff_measure_dist_gt`](../../GradientFlows/Ch5/MapConvergence.lean#L34)
- [`GradientFlows.MetricLp`](../../GradientFlows/Ch5/MetricLp.lean#L38)
- [`GradientFlows.memMetricLp_iff_lintegral_dist_rpow`](../../GradientFlows/Ch5/MetricLp.lean#L163)
- [`GradientFlows.MemMetricLp.edist_rpow_toMetricLp`](../../GradientFlows/Ch5/MetricLp.lean#L179)
- [`GradientFlows.metricLp_completeSpace_iff`](../../GradientFlows/Ch5/MetricLp.lean#L152)
- [`GradientFlows.lpIsometryEquivMetricLp`](../../GradientFlows/Ch5/MetricLp.lean#L232)
- [`GradientFlows.integral_inner_left_map`](../../GradientFlows/Ch5/MetricLp.lean#L257)
- [`GradientFlows.enorm_toLp_rpow_eq_lintegral`](../../GradientFlows/Ch5/MetricLp.lean#L250)
- [`GradientFlows.jensen_erealIntegral`](../../GradientFlows/Ch5/MetricLp.lean#L292)

### `AGS-5.4.1` — Lemma 5.4.1: narrow convergence of induced plans ⇔ convergence in measure

pp. 125–126, Lemma 5.4.1, (5.4.8).

`(i × r_n)#μ → (i × r)#μ` narrowly iff `r_n → r` in `μ`-measure; and the `(r_n)#μ` have uniformly
integrable `p`-moments iff `r_n → r` in `L^p(μ;Y)`, provided the preceding convergence in measure holds.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.7`, `AGS-5.2.2`, `AGS-5.4.0`

**Errata** · `err:ch5-map-moments`, `err:ch5-graph-approximation`

- [`GradientFlows.tendsto_graphPlan_iff_tendstoInMeasure`](../../GradientFlows/Ch5/MapConvergence.lean#L93)
- [`GradientFlows.hasUnifIntegrableMoments_iff_tendsto_metricLp`](../../GradientFlows/Ch5/MapConvergence.lean#L223)
- [`GradientFlows.tendsto_lintegral_map_dist_rpow_of_tendsto_metricLp`](../../GradientFlows/Ch5/MapConvergence.lean#L256)

### `AGS-5.4.2` — Definitions 5.4.2–5.4.3: barycentric projection, weak and strong convergence of vector fields

pp. 126–127, Definitions 5.4.2, 5.4.3.

`γ̄(x₁) = ∫ x₂ dγ_{x₁}` (5.4.9); `v_n ∈ L¹(μ_n; X)` converges weakly (5.4.10) or strongly in `L^p`
(5.4.11); uniqueness of the limit.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.11`, `AGS-5.3.1`, `AGS-5.4.0`

- [`GradientFlows.barycentricProjection`](../../GradientFlows/Ch5/VectorFields.lean#L48)
- [`GradientFlows.barycentricProjection_graphPlan`](../../GradientFlows/Ch5/VectorFields.lean#L147)
- [`GradientFlows.erealIntegral_barycentricProjection_le`](../../GradientFlows/Ch5/VectorFields.lean#L332)
- [`GradientFlows.WeaklyConvergesVec`](../../GradientFlows/Ch5/VectorFields.lean#L798)
- [`GradientFlows.WeaklyConvergesVecBasis`](../../GradientFlows/Ch5/VectorFields.lean#L806)
- [`GradientFlows.StronglyConvergesVecLp`](../../GradientFlows/Ch5/VectorFields.lean#L822)
- [`GradientFlows.WeaklyConvergesVec.unique`](../../GradientFlows/Ch5/VectorFields.lean#L1092)

### `AGS-5.4.4` — Theorem 5.4.4: compactness and convergence of vector fields

pp. 127–128, Theorem 5.4.4.

Under (5.4.12): (i) limit points of `γ_n = (i × v_n)#μ_n` in `P(X_w × X_w)` and weak limit points of
`v_n`; (ii) weak limit ⇔ barycenter of every limit plan, with (5.4.13) for convex l.s.c. `g`;
(iii) strong convergence ⇒ `γ_n → (i × v)#μ`, (5.4.14), the strong-topology upgrade, and (5.4.15).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.10`, `AGS-5.1.12`, `AGS-5.1.13`, `AGS-5.1.7`, `AGS-5.2.2`, `AGS-5.4.2`

**Errata** · `err:ch5-544-weak-tight`

- [`GradientFlows.WeakNormData.isCompact_closure_weakNormProd_graphPlan`](../../GradientFlows/Ch5/VectorFields.lean#L1653)
- [`GradientFlows.WeakNormData.exists_limit_plan_graphPlan`](../../GradientFlows/Ch5/VectorFields.lean#L1689)
- [`GradientFlows.WeakNormData.ae_eq_barycentricProjection_of_weaklyConvergesVecBasis`](../../GradientFlows/Ch5/VectorFields.lean#L1743)
- [`GradientFlows.WeakNormData.weaklyConvergesVecBasis_iff_forall_limit_barycentricProjection`](../../GradientFlows/Ch5/VectorFields.lean#L1782)
- [`GradientFlows.WeakNormData.erealIntegral_le_liminf_of_weaklyConvergesVec`](../../GradientFlows/Ch5/VectorFields.lean#L1872)
- [`GradientFlows.WeakNormData.tendsto_weakNormLeftProb_graphPlan_of_stronglyConvergesVecLp`](../../GradientFlows/Ch5/VectorFields.lean#L1990)
- [`GradientFlows.WeakNormData.tendsto_graphPlan_of_stronglyConvergesVecLp`](../../GradientFlows/Ch5/VectorFields.lean#L2233)
- [`GradientFlows.WeakNormData.tendsto_integral_of_stronglyConvergesVecLp`](../../GradientFlows/Ch5/VectorFields.lean#L2283)
- [`GradientFlows.WeakNormData.exists_weak_limit_vec_of_isWeaklyTight`](../../GradientFlows/Ch5/VectorFields.lean#L1718)
- [`GradientFlows.WeakNormData.weaklyConvergesVec_iff_forall_limit_barycentricProjection`](../../GradientFlows/Ch5/VectorFields.lean#L1826)

### `AGS-5.5.1` — Definition 5.5.1 and Remark 5.5.2: approximate limits and differentials

pp. 128–129, Definition 5.5.1, Remark 5.5.2.

Approximate limit/differential via a function `g` continuous/differentiable at `x` agreeing with `f`
off a set of density `0` at `x`; well-posedness; equivalence with the classical definition; locality.
Remark 5.5.2: a measurable `f` has an approximate limit a.e., equal to `f` a.e.; density points.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.HasDensity`](../../GradientFlows/Ch5/ApproxDiff.lean#L61)
- [`GradientFlows.HasApproxLimitAt`](../../GradientFlows/Ch5/ApproxDiff.lean#L334)
- [`GradientFlows.HasApproxFDerivAt`](../../GradientFlows/Ch5/ApproxDiff.lean#L382)
- [`GradientFlows.approxLimit`](../../GradientFlows/Ch5/ApproxDiff.lean#L342)
- [`GradientFlows.approxFDeriv`](../../GradientFlows/Ch5/ApproxDiff.lean#L393)
- [`GradientFlows.HasApproxLimitAt.unique`](../../GradientFlows/Ch5/ApproxDiff.lean#L481)
- [`GradientFlows.HasApproxFDerivAt.unique`](../../GradientFlows/Ch5/ApproxDiff.lean#L525)
- [`GradientFlows.hasApproxLimitAt_iff_hasDensity_zero`](../../GradientFlows/Ch5/ApproxDiff.lean#L652)
- [`GradientFlows.hasApproxFDerivAt_iff_hasDensity_zero`](../../GradientFlows/Ch5/ApproxDiff.lean#L775)
- [`GradientFlows.ae_hasDensity_one`](../../GradientFlows/Ch5/ApproxDiff.lean#L933)
- [`GradientFlows.ae_hasApproxLimitAt_of_aemeasurable`](../../GradientFlows/Ch5/ApproxDiff.lean#L1012)
- [`GradientFlows.approxLimit_ae_eq_of_aemeasurable`](../../GradientFlows/Ch5/ApproxDiff.lean#L1055)

### `AGS-5.5.2` — Area formula (5.5.1)–(5.5.2)

pp. 128–129, (5.5.1)–(5.5.2).

On the (Borel) set `Σ_f` of approximate differentiability: `Σ_n ↑ Σ_f` with `f̃|Σ_n` Lipschitz
(Federer 3.1.8), and `∫_{Σ_f} h |det ∇̃f| = ∫ Σ_{x ∈ Σ_f ∩ f̃⁻¹(y)} h(x) dy`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.1`

- [`GradientFlows.fiberSum`](../../GradientFlows/Ch5/AreaFormula.lean#L58)
- [`GradientFlows.lintegral_fiberSum`](../../GradientFlows/Ch5/AreaFormula.lean#L246)
- [`GradientFlows.aemeasurable_fiberSum`](../../GradientFlows/Ch5/AreaFormula.lean#L257)
- [`GradientFlows.lintegral_fiberSum_of_injOn`](../../GradientFlows/Ch5/AreaFormula.lean#L132)
- [`GradientFlows.lintegral_fiberSum_approxLimit`](../../GradientFlows/Ch5/AreaFormula.lean#L348)
- [`GradientFlows.exists_monotone_lipschitzOnWith_approxLimit`](../../GradientFlows/Ch5/FedererCover.lean#L217)
- [`GradientFlows.exists_monotone_lipschitzOnWith_cover`](../../GradientFlows/Ch5/FedererCover.lean#L179)
- [`GradientFlows.dist_le_of_mem_coverPiece`](../../GradientFlows/Ch5/FedererCover.lean#L103)
- [`GradientFlows.nullMeasurableSet_approxDifferentiableAt`](../../GradientFlows/Ch5/FedererCover.lean#L252)
- [`GradientFlows.lintegral_fiberSum_of_lipschitz_cover`](../../GradientFlows/Ch5/FedererCover.lean#L297)
- [`GradientFlows.lintegral_fiberSum_approxLimit_of_subset`](../../GradientFlows/Ch5/FedererCover.lean#L343)
- [`GradientFlows.lintegral_fiberSum_approxDifferentiableAt`](../../GradientFlows/Ch5/FedererCover.lean#L359)
- [`GradientFlows.ApproxDifferentiableAt.exists_hasDensity_badSet`](../../GradientFlows/Ch5/FedererCover.lean#L202)
- [`GradientFlows.ApproxDifferentiableAt.hasApproxFDerivAt_approxLimit`](../../GradientFlows/Ch5/FedererCover.lean#L231)
- [`GradientFlows.aemeasurable_approxLimit`](../../GradientFlows/Ch5/FedererCover.lean#L246)
- [`GradientFlows.lintegral_fiberSum_of_lipschitzOnWith`](../../GradientFlows/Ch5/AreaFormula.lean#L277)
- [`GradientFlows.addHaar_image_eq_zero_of_lipschitzOnWith`](../../GradientFlows/Ch5/AreaFormula.lean#L265)

### `AGS-5.5.3` — Lemma 5.5.3 and (5.5.3): density of the push-forward

p. 130, Lemma 5.5.3, (5.5.3).

`f#(ρ𝓛ᵈ) ≪ 𝓛ᵈ` iff `|det ∇̃f| > 0` for `ρ𝓛ᵈ`-a.e. point of `Σ`, with density `ρ/|det ∇̃f| ∘ f̃⁻¹` on `f̃(Σ)`; the
integral rule (5.5.3) for `F ≥ 0`, `F(0) = 0`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.2`

**Errata** · `err:ch5-push-density-zero`

- [`GradientFlows.map_withDensity_absolutelyContinuous_iff_fderivWithin`](../../GradientFlows/Ch5/PushForwardDensity.lean#L536)
- [`GradientFlows.map_withDensity_eq_withDensity_fiberSum_fderivWithin`](../../GradientFlows/Ch5/PushForwardDensity.lean#L556)
- [`GradientFlows.lintegral_comp_rnDeriv_map_withDensity_fderivWithin`](../../GradientFlows/Ch5/PushForwardDensity.lean#L580)
- [`GradientFlows.lintegral_comp_toReal_rnDeriv_map_withDensity_fderivWithin`](../../GradientFlows/Ch5/PushForwardDensity.lean#L599)
- [`GradientFlows.map_withDensity_absolutelyContinuous_iff_ae_approxDifferentiableAt`](../../GradientFlows/Ch5/PushForwardApprox.lean#L133)
- [`GradientFlows.map_withDensity_eq_withDensity_fiberSum_approxDifferentiableAt`](../../GradientFlows/Ch5/PushForwardApprox.lean#L195)
- [`GradientFlows.lintegral_comp_rnDeriv_map_withDensity_approxLimit_of_subset`](../../GradientFlows/Ch5/PushForwardApprox.lean#L225)
- [`GradientFlows.lintegral_comp_toReal_rnDeriv_map_withDensity_approxLimit_of_subset`](../../GradientFlows/Ch5/PushForwardApprox.lean#L251)

### `AGS-5.5.4` — Theorem 5.5.4 (Aleksandrov) and monotonicity of `∇g`

pp. 130–131, Theorem 5.5.4.

A convex `g : ℝᵈ → ℝ` has a.e. a second-order Taylor expansion (5.5.4) with symmetric Hessian; `∇g`
is monotone, injective on `D(∇g)` if `g` is strictly convex, with `|det ∇²g| > 0` if `g` is uniformly
convex.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.5.1`, `AGS-5.5.2`

**Errata** · `err:ch5-aleksandrov-quadratic`

- [`GradientFlows.HasSubgradientAt`](../../GradientFlows/Ch5/ConvexResolvent.lean#L68)
- [`GradientFlows.convexResolvent`](../../GradientFlows/Ch5/ConvexResolvent.lean#L515)
- [`GradientFlows.lipschitzWith_convexResolvent`](../../GradientFlows/Ch5/ConvexResolvent.lean#L566)
- [`GradientFlows.gradient_monotone`](../../GradientFlows/Ch5/ConvexResolvent.lean#L172)
- [`GradientFlows.gradient_injOn_of_strictConvexOn`](../../GradientFlows/Ch5/ConvexResolvent.lean#L186)
- [`GradientFlows.ae_subgradient_expansion`](../../GradientFlows/Ch5/AleksandrovDiff.lean#L121)
- [`GradientFlows.ae_hasFDerivAt_subgradient_selection`](../../GradientFlows/Ch5/AleksandrovDiff.lean#L160)
- [`GradientFlows.ae_hasFDerivWithinAt_gradient`](../../GradientFlows/Ch5/AleksandrovDiff.lean#L173)
- [`GradientFlows.isLittleO_taylor_of_hasFDerivAt_subgradient`](../../GradientFlows/Ch5/AleksandrovTaylor.lean#L121)
- [`GradientFlows.isSymmetric_of_hasFDerivAt_subgradient`](../../GradientFlows/Ch5/AleksandrovTaylor.lean#L155)
- [`GradientFlows.aleksandrov`](../../GradientFlows/Ch5/Aleksandrov.lean#L36)
- [`GradientFlows.abs_det_pos_of_hasFDerivWithinAt_gradient_of_strongConvexOn`](../../GradientFlows/Ch5/StrongConvexHessian.lean#L365)
- [`GradientFlows.pow_finrank_le_det_of_hasFDerivAt_subgradient_of_strongConvexOn`](../../GradientFlows/Ch5/StrongConvexHessian.lean#L374)
- [`GradientFlows.aleksandrov_of_strongConvexOn`](../../GradientFlows/Ch5/StrongConvexHessian.lean#L394)
