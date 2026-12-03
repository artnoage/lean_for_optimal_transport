# Chapter 8

### `AGS-8.0.1` — (8.1.3), (8.3.1)–(8.3.5), (8.3.8): duality map, test functions, continuity equation

pp. 169, 182–183, (8.1.3), (8.3.1)–(8.3.5), (8.3.8).

The duality map `j_p` and its identities (8.3.3)–(8.3.5): `‖j_p v‖_q^q = ‖v‖_p^p = ∫ ⟨j_p v, v⟩`,
`j_q ∘ j_p = id`, and the subgradient inequality `‖v‖^p/p − ‖w‖^p/p ≥ ⟨j_p w, v − w⟩`. Cylindrical test
functions on `X × I`; the continuity equation in the distributional sense; divergence-free fields.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.11`

- [`GradientFlows.hilbertDualityMap`](../../GradientFlows/Ch8/ContinuityEquation.lean#L46)
- [`GradientFlows.norm_hilbertDualityMap_rpow`](../../GradientFlows/Ch8/ContinuityEquation.lean#L74)
- [`GradientFlows.hilbertDualityMap_hilbertDualityMap`](../../GradientFlows/Ch8/ContinuityEquation.lean#L79)
- [`GradientFlows.inner_hilbertDualityMap_sub_le`](../../GradientFlows/Ch8/ContinuityEquation.lean#L92)
- [`GradientFlows.CylindricalTimeFun`](../../GradientFlows/Ch8/ContinuityEquation.lean#L133)
- [`GradientFlows.IsContinuityEq`](../../GradientFlows/Ch8/ContinuityEquation.lean#L353)
- [`GradientFlows.IsDivFree`](../../GradientFlows/Ch8/ContinuityEquation.lean#L363)
- [`GradientFlows.isContinuityEq_dirac`](../../GradientFlows/Ch8/ContinuityEquation.lean#L404)

### `AGS-8.0.3` — (8.0.3): the Benamou–Brenier formula

p. 168, (8.0.3) and the paragraph after it.

For `μ₀, μ₁ ∈ P_2(X)`, `W_2²(μ₀, μ₁)` is the minimum of `∫₀¹ ‖v_t‖²_{L²(μ_t)} dt` over solutions of the
continuity equation joining them. `≥` from `AGS-8.3.1b` and (1.1.1); attainment along a geodesic with its
tangent field (`AGS-8.3.1`, `AGS-7.2.2`). The book states it in the introduction; the same holds for
`p > 1` with `∫₀¹ ‖v_t‖_p^p dt` and `W_p^p`.

**Status** · open. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-7.2.2`, `AGS-8.3.1`, `AGS-8.3.1b`

### `AGS-8.1.1` — Remark 8.1.1 and (8.1.4): more general test functions

pp. 169–170, Remark 8.1.1, (8.1.4).

Under (8.1.2), (8.1.3) holds for `C_c¹` test functions, and for bounded `C¹` test functions with bounded
gradient whose support has compact projection in time. Equivalent form (8.1.4): `t ↦ ∫ ζ dμ_t` has
distributional derivative `∫ ⟨∇ζ, v_t⟩ dμ_t` for every `ζ ∈ C_c^∞(ℝᵈ)`.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-8.0.1`

### `AGS-8.1.2` — Lemma 8.1.2: narrowly continuous representative, (8.1.5)

pp. 170–171, Lemma 8.1.2.

A Borel solution with (8.1.2) agrees a.e. in time with a narrowly continuous curve `μ̃_t` on `[0, T]`, and
(8.1.5) holds for `ϕ ∈ C_c¹(ℝᵈ × [0, T])` and `t₁ ≤ t₂`. Proof: `W^{1,1}` in time for a countable dense
family of test functions, tightness from cut-offs `ζ_k`.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-5.1.3`, `AGS-8.1.1`

### `AGS-8.1.3` — Lemma 8.1.3: time rescaling

p. 171, Lemma 8.1.3.

For a strictly increasing absolutely continuous `t(s)` with absolutely continuous inverse, `(μ_t, v_t)`
solves (8.1.1) iff `(μ ∘ t, t′ · v ∘ t)` does.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-8.0.1`, `AGS-8.1.1`

### `AGS-8.1.4` — Lemma 8.1.4: the characteristic system

p. 172, Lemma 8.1.4, (8.1.8)–(8.1.11).

Under (8.1.8) the ODE (8.1.9) has a unique maximal solution on a relatively open interval of `[0, T]`;
bounded solutions are global; under the global bound (8.1.10) the flow satisfies (8.1.11).
Carathéodory ODE (Borel in `t`, locally Lipschitz in `x` with integrable constants): Mathlib's
Picard–Lindelöf is for continuous-in-time fields, so this may need extending.

Lean scope: The library includes forward existence, uniqueness, continuation and estimates for Carathéodory fields.

**Status** · in progress. **Scope** · partial.

- [`GradientFlows.CaratheodoryOn`](../../GradientFlows/Ch8/Caratheodory.lean#L164)
- [`GradientFlows.CaratheodoryOn.exists_solution`](../../GradientFlows/Ch8/Caratheodory.lean#L301)
- [`GradientFlows.CaratheodoryOn.eq_solution`](../../GradientFlows/Ch8/Caratheodory.lean#L342)
- [`GradientFlows.CaratheodoryOn.dist_solution_le`](../../GradientFlows/Ch8/Caratheodory.lean#L350)
- [`GradientFlows.le_mul_exp_integral_of_le_add_integral`](../../GradientFlows/Ch8/Caratheodory.lean#L41)
- [`GradientFlows.LocCaratheodoryOn`](../../GradientFlows/Ch8/Caratheodory.lean#L389)
- [`GradientFlows.LocCaratheodoryOn.unique`](../../GradientFlows/Ch8/Caratheodory.lean#L544)
- [`GradientFlows.LocCaratheodoryOn.exists_of_bound`](../../GradientFlows/Ch8/Caratheodory.lean#L565)
- [`GradientFlows.LocCaratheodoryOn.exists_sol_gt`](../../GradientFlows/Ch8/Caratheodory.lean#L653)
- [`GradientFlows.LocCaratheodoryOn.exists_nhds_sol`](../../GradientFlows/Ch8/Caratheodory.lean#L624)
- [`GradientFlows.IsODESolOn.norm_sub_le_integral`](../../GradientFlows/Ch8/Caratheodory.lean#L686)

### `AGS-8.1.5` — Remark 8.1.5: characteristics for the backward equation

pp. 172–173, Remark 8.1.5, (8.1.12)–(8.1.13).

Under (8.1.10), (8.1.13) is a classical solution of the backward problem (8.1.12). The book's last
sentence cites (8.1.19); (8.1.12) seems meant (check in the PDF; possible erratum).

Lean scope: Lean covers smooth fields with zero terminal data.

**Status** · accepted by Lean. **Scope** · partial.

**Depends on** · `AGS-8.1.4`

**Errata** · `err:ch8-remark-815-reference`

- [`GradientFlows.C1Field.dualDeriv_apply_timeField`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L561)
- [`GradientFlows.C1Field.dualFun_eq_zero_of_le`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L571)
- [`GradientFlows.C1Field.contDiff_dualFun`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L461)
- [`GradientFlows.C1Field.hasCompactSupport_dualFun`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L532)
- [`GradientFlows.C1Field.hasFDerivAt_flow`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L155)
- [`GradientFlows.C1Field.continuousOn_jac`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L330)
- [`GradientFlows.C1Field.flow_add`](../../GradientFlows/Ch8/FlowDifferentiability.lean#L351)

### `AGS-8.1.6` — Lemma 8.1.6: transport along characteristics solves the equation

p. 173, Lemma 8.1.6.

Under (8.1.8), (8.1.2) and (8.1.14), `μ_t = (X_t)_# μ₀` is a narrowly continuous solution on `[0, t̄]`.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-8.0.1`, `AGS-8.1.4`

- [`GradientFlows.LocCaratheodoryOn.isContinuityEq_transportLaw`](../../GradientFlows/Ch8/Characteristics.lean#L278)
- [`GradientFlows.LocCaratheodoryOn.continuous_transportLaw`](../../GradientFlows/Ch8/Characteristics.lean#L261)
- [`GradientFlows.transportLaw`](../../GradientFlows/Ch8/Characteristics.lean#L251)
- [`GradientFlows.odeFlow`](../../GradientFlows/Ch8/Characteristics.lean#L56)
- [`GradientFlows.LocCaratheodoryOn.integral_along_odeFlow_eq_zero`](../../GradientFlows/Ch8/Characteristics.lean#L163)
- [`GradientFlows.LocCaratheodoryOn.isOpen_odeDomain`](../../GradientFlows/Ch8/Characteristics.lean#L105)
- [`GradientFlows.LocCaratheodoryOn.measurable_odeFlow_uncurry`](../../GradientFlows/Ch8/Characteristics.lean#L149)

### `AGS-8.1.7` — Proposition 8.1.7: uniqueness and comparison

pp. 174–175, Proposition 8.1.7, (8.1.15)–(8.1.19).

A narrowly continuous family of signed measures solving the equation with `σ₀ ≤ 0`, (8.1.15) and the local
bounds stays `≤ 0`. Duality argument: smooth solutions of the backward equation for mollified fields,
cut-offs `χ_R`.

Lean scope: The library supplies auxiliary duality estimates. The full comparison theorem is open.

**Status** · in progress. **Scope** · partial.

**Depends on** · `AGS-8.1.1`, `AGS-8.1.5`

### `AGS-8.1.8` — Proposition 8.1.8: representation formula

pp. 175–176, Proposition 8.1.8.

Under (8.1.8) and (8.1.2), characteristics are global for `μ₀`-a.e. `x` and `μ_t = (X_t)_# μ₀` (8.1.20); under
(8.1.21) the velocity is the `Lᵖ` time derivative of the flow, (8.1.22)–(8.1.23).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-1.1.3`, `AGS-8.1.6`, `AGS-8.1.7`

### `AGS-8.1.9` — Lemma 8.1.9: approximation by regular curves

pp. 177, Lemma 8.1.9, (8.1.24)–(8.1.28).

With strictly positive mollifiers `ρ_ε`, `μ_t^ε = μ_t ∗ ρ_ε`, `E_t^ε = (v_t μ_t) ∗ ρ_ε`, `v_t^ε = E_t^ε / μ_t^ε` solve the
equation, satisfy (8.1.8), the bound (8.1.26), and (8.1.27). The last step cites a lower semicontinuity
theorem of Ambrosio–Fusco–Pallara (Theorem 2.34 and Example 2.36 there): to be proved or replaced.

Lean scope: For conditional velocities at finite-action times, Lean proves the moment bound, narrow momentum convergence and strong velocity recovery, including (8.1.27).

**Status** · accepted by Lean. **Scope** · partial.

**Depends on** · `AGS-7.1.10`, `AGS-8.0.1`, `AGS-8.1.10`

**Errata** · `err:ch8-mollification-exceptional-times`

- [`GradientFlows.eLpNorm_conditionalVelocity_le`](../../GradientFlows/Ch8/MollifiedVelocityLimit.lean#L126)
- [`GradientFlows.tendsto_integral_inner_conditionalVelocity`](../../GradientFlows/Ch8/MollifiedVelocityLimit.lean#L160)
- [`GradientFlows.tendsto_eLpNorm_mollifiedConditionalVelocity`](../../GradientFlows/Ch8/MollifiedVelocityLimit.lean#L193)
- [`GradientFlows.tendsto_eLpNorm_conditionalVelocity_sub`](../../GradientFlows/Ch8/MollifiedVelocityLimit.lean#L102)

### `AGS-8.1.10` — Lemma 8.1.10: Jensen's inequality for convolutions

p. 178, Lemma 8.1.10.

For `E ≪ μ` with finite total variation and any convolution kernel `ρ`,
`∫ |E∗ρ / μ∗ρ|^p (μ∗ρ) dx ≤ ∫ |E/μ|^p dμ`. Proof: Jensen for the perspective function
`Φ(z, t) = |z|^p / t^{p−1}` (convex, l.s.c., 1-homogeneous).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

- [`GradientFlows.lintegral_conv_div_le`](../../GradientFlows/Ch8/ConvolutionJensen.lean#L72)
- [`GradientFlows.lintegral_mul_enorm_rpow_le`](../../GradientFlows/Ch8/ConvolutionJensen.lean#L34)

### `AGS-8.2.1` — Theorem 8.2.1: superposition principle

pp. 178–182, Theorem 8.2.1, (8.2.1)–(8.2.8).

A narrowly continuous solution with (8.1.21), `p > 1`, is `(e_t)_# η` for a probability `η` on
`ℝᵈ × C([0, T]; ℝᵈ)` concentrated on `AC^p` solutions of `γ̇ = v_t(γ)`; conversely such an `η` with
(8.2.4) induces a solution. The book notes that this section is not used later.

Lean scope: Lean proves the converse: the evaluation marginals of a suitable path law solve the continuity equation. Construction of a representing law is open.

**Status** · accepted by Lean. **Scope** · partial.

**Depends on** · `AGS-5.1.5`, `AGS-5.2.2`, `AGS-8.1.10`, `AGS-8.1.8`, `AGS-8.1.9`

- [`GradientFlows.IsCharacteristicPathLaw.continuityEquation`](../../GradientFlows/Ch8/PathSuperposition.lean#L182)
- [`GradientFlows.isContinuityEq_of_pathLaw`](../../GradientFlows/Ch8/PathSuperposition.lean#L103)
- [`GradientFlows.continuous_pathMarginals`](../../GradientFlows/Ch8/PathSuperposition.lean#L88)
- [`GradientFlows.CylindricalTimeFun.integral_along_path_eq_zero`](../../GradientFlows/Ch8/PathSuperposition.lean#L45)

### `AGS-8.3.1` — Theorem 8.3.1, first part: absolutely continuous curves solve the continuity equation

pp. 183–185, Theorem 8.3.1, (8.3.6)–(8.3.13).

For an absolutely continuous `μ_t : I → P_p(X)` there is a Borel `v` with `‖v_t‖_{Lᵖ(μ_t)} ≤ |μ′|(t)` a.e.
(8.3.6) solving (8.3.8), and `j_p(v_t)` lies a.e. in the `L^q(μ_t)`-closure of `{∇φ : φ ∈ Cyl(X)}`. Proof:
(8.3.9)–(8.3.10) bound the functional `L(∇φ) = −∫ ∂_s φ dμ` on `L^q(μ_t dt)`; the minimiser of (8.3.11)
gives `v`.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-1.1.4`, `AGS-7.1.0`, `AGS-7.1.3`, `AGS-8.0.1`, `AGS-8.1.3`

### `AGS-8.3.1b` — Theorem 8.3.1, converse: solutions of the continuity equation are absolutely continuous

pp. 185–186.

A narrowly continuous `μ_t : I → P_p(X)` solving the equation with `‖v_t‖_{Lᵖ(μ_t)} ∈ L¹(I)` is absolutely
continuous, with `|μ′|(t) ≤ ‖v_t‖_{Lᵖ(μ_t)}` a.e. Proof: in `ℝᵈ` by `AGS-8.1.9` and `AGS-8.1.8`; in `X` by
projecting on `ℝᵈ` and (7.1.11).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-5.3.1`, `AGS-7.1.3`, `AGS-7.1.4`, `AGS-8.1.10`, `AGS-8.1.8`, `AGS-8.1.9`

### `AGS-8.3.2` — Lemma 8.3.2: finite-dimensional projection of vector fields

pp. 187–188, Lemma 8.3.2.

For `μ ∈ P_p(X)`, `v ∈ Lᵖ(μ; X)` and an orthonormal basis, the projected measures `μ̂^d` and the
conditional fields `v̂^d` (8.3.15) satisfy (i)–(v): convergence in `P_p`, `‖v̂^d‖ ≤ ‖v‖` (8.3.16), the identity
(8.3.17), divergence-freeness is preserved, and (8.3.18)–(8.3.19).

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-5.1.11`, `AGS-5.3.1`, `AGS-5.4.4`, `AGS-8.0.1`

**Errata** · `err:ch8-graph-limit-measure`

- [`GradientFlows.OrthonormalProj.projectField_ae_eq_integral`](../../GradientFlows/Ch8/ProjectedFields.lean#L121)
- [`GradientFlows.OrthonormalProj.support_projectLaw_subset`](../../GradientFlows/Ch8/ProjectedFields.lean#L55)
- [`GradientFlows.OrthonormalProj.regular_projectLaw_coordinates`](../../GradientFlows/Ch8/ProjectedFields.lean#L65)
- [`GradientFlows.WeakNormData.tendsto_wasserstein_projectLaw`](../../GradientFlows/Ch8/ProjectedFields.lean#L213)
- [`GradientFlows.OrthonormalProj.eLpNorm_projectField_le`](../../GradientFlows/Ch8/ProjectedFields.lean#L94)
- [`GradientFlows.OrthonormalProj.integral_inner_projectField`](../../GradientFlows/Ch8/ProjectedFields.lean#L136)
- [`GradientFlows.OrthonormalProj.ae_eq_projectField_of_integral_inner`](../../GradientFlows/Ch8/ProjectedFields.lean#L146)
- [`GradientFlows.OrthonormalProj.isDivFree_projectField`](../../GradientFlows/Ch8/ProjectedFields.lean#L157)
- [`GradientFlows.WeakNormData.tendsto_integral_inner_projectField`](../../GradientFlows/Ch8/ProjectedFields.lean#L219)
- [`GradientFlows.WeakNormData.tendsto_graphIntegral_projectField`](../../GradientFlows/Ch8/ProjectedFields.lean#L254)
- [`GradientFlows.WeakNormData.tendsto_eLpNorm_projectField`](../../GradientFlows/Ch8/ProjectedFields.lean#L280)

### `AGS-8.3.3` — Proposition 8.3.3: approximation by regular measures

pp. 188–189, Proposition 8.3.3.

Divergence-free `(μ, v)` are approximated by `(μ_h, v_h)` supported in `X_h`, regular there,
divergence-free, with `μ_h → μ` in `P_p` and (8.3.21). In (8.3.21) the right side reads `dx`; `dμ(x)` is
required. The counterexample and corrected integration domain are recorded in the errata.

**Status** · accepted by Lean and independently reviewed. **Scope** · full.

**Depends on** · `AGS-8.1.9`, `AGS-8.3.2`

**Errata** · `err:ch8-graph-limit-measure`

- [`GradientFlows.exists_regularVelocityApproximation`](../../GradientFlows/Ch8/RegularVelocityApprox.lean#L291)
- [`GradientFlows.exists_regularVelocityApproximation_basis`](../../GradientFlows/Ch8/RegularVelocityApprox.lean#L354)
- [`GradientFlows.exists_regularVelocityApproximation_finite`](../../GradientFlows/Ch8/RegularVelocityApprox.lean#L361)
- [`GradientFlows.IsRegularVelocityApproximation.tendsto_integral_inner`](../../GradientFlows/Ch8/RegularVelocityApprox.lean#L400)
- [`GradientFlows.IsRegularVelocityApproximation.tendsto_eLpNorm`](../../GradientFlows/Ch8/RegularVelocityApprox.lean#L383)

### `AGS-8.4.1` — Definition 8.4.1: the tangent space `Tan_μ P_p(X)`

p. 189, Definition 8.4.1.

The `Lᵖ(μ; X)`-closure of `{j_q(∇φ) : φ ∈ Cyl(X)}`; equivalently `j_q` of the `L^q`-closure of gradients.

**Status** · accepted by Lean. **Scope** · full.

**Depends on** · `AGS-8.0.1`

- [`GradientFlows.lpDualityMap`](../../GradientFlows/Ch8/TangentBundle.lean#L64)
- [`GradientFlows.lpDualityHomeomorph`](../../GradientFlows/Ch8/TangentBundle.lean#L283)
- [`GradientFlows.tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L714)
- [`GradientFlows.isClosed_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L718)
- [`GradientFlows.dualityGradientLp_mem_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L722)
- [`GradientFlows.tangentSpace_eq_image_cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L728)
- [`GradientFlows.mem_tangentSpace_iff_lpDualityMap_mem_cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L750)
- [`GradientFlows.zero_mem_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L764)
- [`GradientFlows.smul_mem_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L772)

### `AGS-8.4.2` — Lemma 8.4.2: variational selection of tangent vectors

p. 189, Lemma 8.4.2, (8.4.1)–(8.4.3).

`v ∈ Tan_μ` iff `‖v + w‖_p ≥ ‖v‖_p` for every divergence-free `w` (8.4.1); every class modulo divergence-free
fields has a unique element `Π(v)` of minimal norm, it is tangent, and (8.4.2) holds. Needs uniform
convexity (or reflexivity and strict convexity) of `Lᵖ(μ; X)`.

**Status** · accepted by Lean. **Scope** · full.

**Depends on** · `AGS-8.4.1`

- [`GradientFlows.uniformConvexSpace_Lp`](../../GradientFlows/Ch8/LpHilbertDuality.lean#L625)
- [`GradientFlows.lpHilbertDualEquiv`](../../GradientFlows/Ch8/LpHilbertDuality.lean#L1166)
- [`GradientFlows.divFreeSubmodule`](../../GradientFlows/Ch8/TangentBundle.lean#L796)
- [`GradientFlows.isClosed_divFreeSubmodule`](../../GradientFlows/Ch8/TangentBundle.lean#L835)
- [`GradientFlows.mem_cotangentSpace_iff_forall_divFree_integral_eq_zero`](../../GradientFlows/Ch8/TangentBundle.lean#L860)
- [`GradientFlows.mem_tangentSpace_iff_forall_divFree_integral_eq_zero`](../../GradientFlows/Ch8/TangentBundle.lean#L918)
- [`GradientFlows.mem_tangentSpace_iff_forall_divFree_norm_le`](../../GradientFlows/Ch8/TangentBundle.lean#L935)
- [`GradientFlows.existsUnique_tangent_in_divFree_coset`](../../GradientFlows/Ch8/TangentBundle.lean#L954)
- [`GradientFlows.tangentProj`](../../GradientFlows/Ch8/TangentBundle.lean#L998)
- [`GradientFlows.tangentProj_mem_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L1003)
- [`GradientFlows.sub_tangentProj_isDivFree`](../../GradientFlows/Ch8/TangentBundle.lean#L1009)
- [`GradientFlows.norm_tangentProj_le`](../../GradientFlows/Ch8/TangentBundle.lean#L1015)
- [`GradientFlows.eq_tangentProj_of_mem_tangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L1021)
- [`GradientFlows.tangentProj_eq_self_iff`](../../GradientFlows/Ch8/TangentBundle.lean#L1035)
- [`GradientFlows.integral_inner_hilbertDualityMap_sub_tangentProj`](../../GradientFlows/Ch8/TangentBundle.lean#L1049)

### `AGS-8.4.3` — Proposition 8.4.3 and (8.4.4): divergence-free fields

p. 190, Proposition 8.4.3, (8.4.4).

`w` is divergence-free iff `‖v − w‖_p ≥ ‖v‖_p` for every tangent `v`, with equality for some `v` only when
`w = 0`. For `p = 2`, the orthogonal complement of `Tan_μ P_2(X)` is the space of divergence-free fields.

**Status** · accepted by Lean. **Scope** · full.

**Depends on** · `AGS-8.4.2`

- [`GradientFlows.isDivFree_iff_forall_tangent_norm_le`](../../GradientFlows/Ch8/TangentBundle.lean#L1059)
- [`GradientFlows.eq_zero_of_isDivFree_of_norm_sub_eq`](../../GradientFlows/Ch8/TangentBundle.lean#L1099)
- [`GradientFlows.tangentSpaceTwoSubmodule`](../../GradientFlows/Ch8/TangentBundle.lean#L1123)
- [`GradientFlows.coe_tangentSpaceTwoSubmodule`](../../GradientFlows/Ch8/TangentBundle.lean#L1127)
- [`GradientFlows.mem_orthogonal_tangentSpaceTwo_iff`](../../GradientFlows/Ch8/TangentBundle.lean#L1148)

### `AGS-8.4.4` — Remark 8.4.4: cotangent space and quotients

p. 190, Remark 8.4.4, (8.4.5).

`CoTan_μ P_p(X)` (8.4.5) is the `L^q`-closure of gradients; `Tan_μ` is identified with `Lᵖ` modulo
divergence-free fields through `Π`. Mostly notation: a definition and the identification.

**Status** · accepted by Lean. **Scope** · full.

**Depends on** · `AGS-8.4.2`

- [`GradientFlows.add_mem_closure_range_gradientLp`](../../GradientFlows/Ch8/TangentBundle.lean#L399)
- [`GradientFlows.cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L627)
- [`GradientFlows.coe_cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L651)
- [`GradientFlows.isClosed_cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L656)
- [`GradientFlows.gradientLp_mem_cotangentSpace`](../../GradientFlows/Ch8/TangentBundle.lean#L660)
- [`GradientFlows.tangentSpaceEquivQuotient`](../../GradientFlows/Ch8/TangentBundle.lean#L1169)

### `AGS-8.4.5` — Proposition 8.4.5: the tangent vector of an absolutely continuous curve

p. 191, Proposition 8.4.5.

For an absolutely continuous curve and a velocity solving (8.3.7), (8.3.6) holds iff `v_t ∈ Tan_{μ_t}` a.e.;
such `v_t` is unique a.e.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-8.3.1`, `AGS-8.3.1b`, `AGS-8.4.2`

### `AGS-8.4.6` — Proposition 8.4.6: optimal plans along absolutely continuous curves

pp. 191–193, Proposition 8.4.6, (8.4.6)–(8.4.11).

For a.e. `t`, rescaled optimal plans `(π¹, (π² − π¹)/h)_# μ_h` converge in `P_p(X × X)` to `(i × v_t)_# μ_t`
(8.4.6), `W_p(μ_{t+h}, (i + h v_t)_# μ_t) = o(h)` (8.4.7), and for regular `μ_t` the optimal maps satisfy (8.4.8).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-1.1.2`, `AGS-5.4.4`, `AGS-6.2.10`, `AGS-8.4.3`, `AGS-8.4.5`

### `AGS-8.4.7` — Theorem 8.4.7: differentiability of `W_p^p(μ_t, σ)`

pp. 193–194, Theorem 8.4.7.

For a.e. `t`, `d/dt W_p^p(μ_t, σ) = ∫ p |x₁ − x₂|^{p−2} ⟨x₁ − x₂, v_t(x₁)⟩ dγ` for every `γ ∈ Γ_o(μ_t, σ)`
(8.4.12).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-7.1.0`, `AGS-8.4.6`

### `AGS-8.4.8` — Remark 8.4.8: the derivative formula for any velocity field

p. 194, Remark 8.4.8.

(8.4.12) holds for every Borel velocity solving (8.3.8) with `‖v_t‖_p ∈ L¹(I)`, by Proposition 8.5.4.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-8.4.7`, `AGS-8.5.4`

### `AGS-8.5.0` — (8.5.1): the tangent cone of optimal maps `Tan^r_μ P_p(X)`

p. 195, (8.5.1).

The `Lᵖ(μ; X)`-closure of `{λ(r − i) : (i × r)_# μ ∈ Γ_o(μ, r_# μ), λ > 0}`.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-7.1.0`, `AGS-8.0.1`

### `AGS-8.5.1` — Theorem 8.5.1: `Tan_μ P_p(X) = Tan^r_μ P_p(X)`

pp. 195, 198–200, Theorem 8.5.1.

For `1 < p < ∞` and every `μ ∈ P_p(X)`. `⊇` is (8.5.7) from `AGS-8.5.4`; `⊆` from `AGS-8.5.6`, with a
measurable selection for non-regular `μ`.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-7.1.0c`, `AGS-8.5.0`, `AGS-8.5.4`, `AGS-8.5.6`

### `AGS-8.5.2` — Proposition 8.5.2: optimal displacement maps are tangent (regular `μ`)

pp. 195–196, Proposition 8.5.2.

For `μ ∈ P_p^r(X)` and `σ ∈ P_p(X)`, `t_μ^σ − i ∈ Tan_μ P_p(X)`. Bounded support first (mollified potentials
in `ℝᵈ`, then projections), then approximation of `σ` ("details left to the reader": to be written out).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-6.2.10`, `AGS-6.2.4`, `AGS-8.4.1`, `AGS-8.5.3`

### `AGS-8.5.3` — Lemma 8.5.3: stability of optimal maps

p. 196, Lemma 8.5.3.

If `Γ_o(μ, ν)` is a single map `r`, `t_n → i` in `Lᵖ(μ)`, `ν_n → ν` in `P_p`, and `r_n` is optimal from
`(t_n)_# μ` to `ν_n`, then `r_n ∘ t_n → r` in `Lᵖ(μ; X)` (8.5.2).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-5.1.7`, `AGS-5.4.4`, `AGS-7.1.3`

### `AGS-8.5.4` — Proposition 8.5.4: optimal plans are orthogonal to divergence-free fields

p. 197, Proposition 8.5.4.

For `γ ∈ Γ_o(μ, ν)` and divergence-free `w`, `∫ ⟨j_p(x₂ − x₁), w(x₁)⟩ dγ = 0` (8.5.4); hence `r − i ∈ Tan_μ`
for optimal maps (8.5.5), and `Tan^r_μ ⊆ Tan_μ` (8.5.7).

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-7.2.1`, `AGS-8.3.3`, `AGS-8.4.2`, `AGS-8.5.2`

### `AGS-8.5.5` — Corollary 8.5.5: the case `p = 2`

p. 198, Corollary 8.5.5.

`Tan_μ P_2(X) = Tan^r_μ P_2(X)` for every `μ ∈ P_2(X)`: `i + λ⁻¹∇φ` is the gradient of a convex function for
large `λ`, hence optimal.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-7.1.2`, `AGS-8.5.0`, `AGS-8.5.4`

### `AGS-8.5.6` — Proposition 8.5.6: first-order expansion along tangent directions

pp. 198–199, Proposition 8.5.6, (8.5.8)–(8.5.16).

For `v ∈ Tan_μ`, `μ_ε = (i + εv)_# μ`: `W_p(μ, μ_ε)/ε → ‖v‖_p` (8.5.8) and optimal plans satisfy (8.5.9). For
`p ≥ 2` the proof cites the inequality (10.2.4) of Chapter 10; it is elementary and can be proved here.
The case `p < 2` is "completely analogous" in the book: to be written out.

**Status** · in progress. **Scope** · full.

**Depends on** · `AGS-5.2.2`, `AGS-8.4.1`, `AGS-8.4.4`
