# Dependency tree

161 statements, all formalised in Lean. For each: the statement, the Lean theorems, and the
statements it depends on. Names of Lean theorems are relative to the namespace `EVIPaper`.

## HK foundations in Lean (LMS18, LaM19)

### `X3` — Concrete definitions: wrappers, physical cone, plans, guarded energy

Lean definitions of HKMeasure/SHKMeasure, the physical cone with cutoff pi, homogeneous marginals, the finite-cost infimum defining HK^2, densities and the guarded relaxed energy.

Lean: `HKMeasure`, `SHKMeasure`, `PhysicalCone`, `PhysicalCone.costSq`, `homogeneousMarginal`, `AdmissiblePlan`, `hkCostInf`, `measureDensity`, `relaxedEnergy`

### `G11` — Physical cone: metric, Borel structure, second countability

For a Borel metric base X the cone C(X) with d^2 = r0^2 + r1^2 - 2 r0 r1 cos(d ∧ pi) is a metric space whose measurable structure is Borel; it is second countable/complete if X is.

Lean: `PhysicalCone.dist_sq`, `PhysicalCone.instBorelSpace`, `PhysicalCone.instSecondCountableTopology`, `PhysicalCone.instCompleteSpace`

Depends on: `X3`

### `M2` — Gluing of finite plans (ordinary and homogeneous)

Finite plans with a common marginal can be glued; the homogeneous three-plan gluing keeps exact adjacent costs and admissibility.

Lean: `FinitePlan.exists_gluing`, `exists_homogeneous_gluing`, `admissiblePlan_outer_of_adjacent`

Depends on: `X3`

### `M5` — Prokhorov compactness for finite measures

Bounded mass and uniformly small mass outside compact sets give compact narrow closure; the converse holds on complete separable metric spaces; the narrow topology is metrizable.

Lean: `FiniteMeasureOps.isCompact_closure_of_mass_le_of_tight`, `FiniteMeasureOps.isCompact_closure_iff_mass_bounded_and_tight`, `FiniteMeasureOps.metrizableSpace_finiteMeasure`

### `E16` — The cutoff-pi and cutoff-pi/2 cone infima agree

For finite cone plans with prescribed homogeneous marginals the infimum of the cost with cutoff pi equals the one with cutoff pi/2, including zero endpoints.

Lean: `EVIPaper.hkCostInf_eq_hkHalfCostInf`

Depends on: `X3`

### `E5` — HK is a metric; mass bounds; subadditivity

On a complete second-countable Borel metric base the cone infimum defines a metric on finite measures with HK^2(mu,0)=mu(X), (sqrt m0 - sqrt m1)^2 <= HK^2 <= m0+m1 and subadditivity (2.3).

Lean: `hkDistance_sq_add_le`, `hkDistance_sq_le_mass_add`, `hkDistance_zero_right_sq`

Depends on: `G11`, `M2`

### `E4` — Attainment: optimal cone plans exist

Every pair of finite measures on a complete second-countable metric space has an optimal probability plan on the joint-radius sphere of the cone.

Lean: `exists_sphericalPlan_attaining_hkCostInf`

Depends on: `G11`, `M5`

### `E9` — Scaling identity (2.5) and scaling of optimal plans

HK^2(r0^2 mu0, r1^2 mu1) = r0 r1 HK^2(mu0,mu1) + (r0^2 - r0 r1) m0 + (r1^2 - r0 r1) m1 for r0, r1 >= 0; minimising cone and LET plans scale accordingly.

Lean: `hkDistance_sq_scaleRadius`

Depends on: `E5`

### `E6` — LET = HK^2, attainment, correspondence of optimal plans

On a Polish metric base the logarithmic entropy-transport minimum equals HK^2 for all finite measures, is attained, and its minimisers correspond to optimal cone plans (all of LMS18 Thm 7.20 with the corrected Lemma 7.9(iii)).

Lean: `LogEntropyTransport.iInf_objective_eq_hkDistance_sq`, `LogEntropyTransport.exists_ordinaryPlan_minimizes`, `LogEntropyTransport.exists_minimizer_lifting_dilatedActivePlan`

Depends on: `E16`, `E4`, `E5`, `M2`

### `E7` — HK metrises narrow convergence; complete and separable

On a complete second-countable Borel metric base, HK convergence is narrow convergence of finite measures and (M(X),HK) is complete and separable.

Lean: `HKMeasure.metricTopology_eq_narrowTopology`

Depends on: `E5`, `M5`

### `E11` — Transport–growth upper bounds (2.11), (2.12)

If mu_i = (T_i)#(q_i^2 eta) then HK^2(mu0,mu1) <= ∫ (q0^2+q1^2-2 q0 q1 cos(|T0-T1| ∧ pi/2)) d eta, and the split-source version for finitely many pieces; composition rule LMS23 (2.16).

Lean: `EVIPaper.hkDistance_sq_le_transportGrowth`, `EVIPaper.hkDistance_sq_le_transportGrowth_split`

Depends on: `E16`, `E5`

### `E→` — Interface (a) instantiated: HKSpace for finite measures

The finite Borel measures on a complete second-countable metric space, with the cone-infimum distance, total mass, zero measure and squared-radius action, satisfy every field of the Lean interface HKSpace.

Lean: `HKMeasure.hkSpace`

Depends on: `E5`, `E9`

### `S1` — SHK is the arccosine metric on probabilities

SHK(nu0,nu1) = arccos(1 - HK^2(nu0,nu1)/2) is a metric on probabilities, bounded by pi/2, with both chord comparisons with HK.

Lean: `SHKMeasure.sphere`

Depends on: `E→`

### `S2` — (M(X),HK) is the metric cone over (P(X),SHK)

On a nonempty base, HK^2(r0^2 nu0, r1^2 nu1) = r0^2 + r1^2 - 2 r0 r1 cos SHK(nu0,nu1): the finite measures form the metric cone over the probabilities.

Lean: `SHKMeasure.metricCone`

Depends on: `E9`, `S1`

### `S4` — Total mass along an HK geodesic (2.6)

Along any given HK geodesic the mass is m(t) = (1-t) m0 + t m1 - t(1-t) HK^2(mu0,mu1).

Lean: `Sec2.prelim_eq_mass_measures`

Depends on: `S2`

### `G3` — Geodesics of a cone versus geodesics of its base

Geodesics of the cone between points of positive radius with base distance in (0,pi) correspond bijectively to geodesics of the base, by an explicit reparametrisation (LaM19 Thms 2.6, 2.7).

Lean: `Sec2.MetricCone.positiveGeodesicEquiv`, `Sec2.MetricCone.positiveGeodesicEquiv_symm_at_angle`, `Sec2.shkPositiveGeodesicEquiv_normalize`

Depends on: `S2`, `tr:lift.unique`

### `E8` — Existence of HK geodesics on closed convex domains

For a closed convex subset of a complete second-countable real normed space (in particular closed convex Omega in R^d; empty set and zero endpoints included) any two finite measures are joined by a constant-speed HK geodesic, obtained by interpolating the completed cone lift of an ordinary optimal plan. More generally for a complete second-countable metric space with a jointly measurable choice of geodesics between points at distance below pi/2.

Lean: `hk_geodesicSpace_closed_convex`, `hk_geodesicSpace_of_measurable_short_segments`, `exists_hkGeodesic_of_ordinary_minimizer`

Depends on: `E4`, `E5`, `E6`

### `S3.top` — SHK: complete, separable, narrow topology, compact over a compact base

(P(X),SHK) is complete and separable and SHK metrises narrow convergence on a complete second-countable Borel metric base; P(X) is compact for compact X.

Lean: `SHKMeasure.instCompleteSpace`, `SHKMeasure.instSeparableSpace`, `SHKMeasure.metricTopology_eq_narrowTopology`, `SHKMeasure.instCompactSpace`

Depends on: `E7`, `S1`

### `S3.geo` — SHK is geodesic; correspondence of SHK and HK geodesics

On a complete second-countable metric space X with its Borel sets, (P(X),SHK) is geodesic if (M(X),HK) is geodesic. This holds in particular on every closed convex subset of a complete separable real normed space. For distinct probabilities on X, the geodesics joining them in HK and in SHK correspond in both directions by normalisation and reparametrisation.

Lean: `shk_geodesicSpace_of_hk`, `shk_geodesicSpace_closed_convex`, `shk_project_hk_geodesic`, `shk_lift_to_hk_geodesic`

Depends on: `E8`, `G3`, `S2`, `tr:lift.unique`

### `P3.1` — Interface (c): radial growth bound of relaxed energies

For a probability nu on a nonempty complete second-countable Borel metric base, a sigma-finite reference, a real L >= E'_inf, and the negative part of the energy finite on every finite measure (supplied by a finite reference or by e0 > -inf): E(r^2 nu) <= E(s^2 nu) + L (r^2 - s^2) for 0 < s <= r, singular part included.

Lean: `Sec3.radialGrowthBound_relaxedEnergy`, `relaxedEnergy_smul_le`

Depends on: `S2`, `prelim:energy`

## Abstract EVI theory (Muratori–Savaré)

### `MuS20.EVI` — EVI basics in integral form (Muratori–Savaré)

For the integral form of EVI and a lower semicontinuous functional that is nowhere -inf: contraction, uniqueness, monotone energy and the exponential form. MuS20 Cor. 3.8: if phi > -inf has complete sublevels and from every point of D0 there starts an EVI_lambda solution, then there is an EVI_lambda flow on the closure of the union of D0 and all points reached at positive times by these solutions; improvement of the constant assumes NeverBot and joining geodesics with the stronger endpoint inequality (Cor. 3.12).

Lean: `evi_contraction`, `evi_unique`, `prelim_eq_expEVI`

## Manuscript §2: preliminaries (quoted facts and cut lemmas)

### `prelim:EVIprop` — Equivalent forms and consequences of EVI (Proposition 2.15)

For a proper lower semicontinuous energy, the positive-time Dini EVI is equivalent to the integrated inequality for every finite-energy observer on every interval 0 < s < t, together with local integrability of the energy and squared observer distances. Local integrability of the extended energy includes finiteness almost everywhere. The proposition also gives contraction, uniqueness and energy monotonicity (MuS20 Thms 3.3, 3.5).

Lean: `Sec2.prelim_EVIprop_iff_integrated_evi`, `Sec2.isEVISolutionDini_iff_isEVISolution`

Depends on: `FIX.dini-to-integral`, `MuS20.EVI`

### `prelim:envelope` — Moreau envelope lemma (Lemma 2.17)

For proper lsc phi with a quadratic lower bound the Moreau–Yosida envelope is bounded below explicitly, monotone in the parameter and converges to phi(x).

Lean: `prelim_envelope_lower`, `prelim_envelope_tendsto`

### `prelim:MS-error.est` — The two MM error estimates with their constants (Lean part of Theorem 2.18)

For lambda <= 0, t_tau = ceil(t/tau) tau, 0 < tau < 1, -12 lambda tau <= 1, phi weakly geodesically lambda-convex on a geodesic metric space with an EVI_lambda flow on the closure of dom phi and exact steps: for u_0 in the flow domain and U^0 in dom phi, (2.30) bounds the distance to the piecewise constant interpolant. If U^0 also has finite metric slope, (2.31) bounds that distance by exp(-lambda t) d(u_0,U^0) plus a term of order sqrt(tau) on each bounded time interval. Part (b) has its own hypotheses.

Lean: `prelim_eq_MSerror`, `ms_error_estimate`, `prelim_eq_MSslope`, `prelim_MS_regular`

Depends on: `MuS20.EVI`, `prelim:envelope`

### `prelim:MS-error` — MM error estimates (Theorem 2.18)

See prelim:MS-error. Hypotheses: lambda <= 0, geodesic metric space, phi weakly geodesically lambda-convex, an EVI_lambda flow on the closure of dom phi, exact steps, 0 < tau < 1, -12 lambda tau <= 1. For u_0 in the flow domain and U^0 in dom phi, (2.30) holds. Estimate (2.31) also requires finite metric slope at U^0. For U^0 = u_0 in dom phi the errors of the piecewise constant and all geodesic interpolants tend to zero locally uniformly in time.

Lean: `Sec2.prelim_eq_MSerror`, `Sec2.finiteEnergy_mm_convergence`, `Sec2.IsMMScheme.exists_geodesicInterpolant`

Depends on: `FIX.mm-finite-energy`, `prelim:MS-error.est`, `prelim:envelope`

### `prelim:MS-convex` — An EVI flow implies convexity along geodesics (Theorem 2.19)

An EVI_lambda flow in D implies the lambda-convexity inequality along every geodesic contained in D with finite-energy endpoints (MuS20 Thm 3.10(4)).

Lean: `prelim_MS_convex`

Depends on: `MuS20.EVI`

### `prelim:energy` — Relaxed internal energy and its bounds (Definition 2.8)

E(mu) = ∫ E(rho) dx + E'_inf mu^s(Omega) for convex E continuous at 0 with E(0)=0, Omega bounded or e0 > -inf; it satisfies e0 mu(Omega) <= E(mu) <= E'_inf mu(Omega).

Lean: `relaxedEnergy`, `Sec2.prelim_eq_energybounds`, `energyNegative_ne_top_of_slopeZero_ne_bot`, `energyNegative_ne_top_of_finite_reference`

Depends on: `X3`

### `prelim:dominated` — Dominated measures (Lemma 2.9)

For nu <= mu the energy of nu is controlled by that of mu (signed restriction estimate), under Omega bounded or e0 > -inf.

Lean: `relaxedEnergy_dominated`, `relaxedEnergy_le_of_dominated`, `relaxedEnergy_restrict_add_le`

Depends on: `prelim:energy`

### `prelim:lsc` — Lower semicontinuity of the relaxed energy (Lemma 2.10)

The relaxed energy is lower semicontinuous for narrow convergence, for HK and for SHK: finite reference measure and any admissible E, or ball-finite reference and finite e0.

Lean: `LSC.lowerSemicontinuous_relaxedEnergy_narrow_finite`, `LSC.lowerSemicontinuous_relaxedEnergy_narrow_of_slopeZero_ne_bot`, `LSC.lowerSemicontinuous_relaxedEnergy_hk_finite`, `LSC.lowerSemicontinuous_relaxedEnergy_shk_finite`, `LSC.lowerSemicontinuous_relaxedEnergy_hk_shk_of_slopeZero_ne_bot`

Depends on: `E7`, `prelim:energy`

### `prelim:HKfacts` — Metric facts on HK (Proposition 2.4)

The LET minimum is attained; (M(Omega),HK) is complete, separable and geodesic and HK metrises narrow convergence; identities (2.3)-(2.6): subadditivity, mass bounds, scaling for r_i >= 0, mass along geodesics.

Lean: `Sec2.prelim_HKfacts_closed_convex`

Depends on: `E4`, `E5`, `E6`, `E7`, `E8`, `E9`, `S4`

### `prelim:cone` — Cone structure (Proposition 2.5)

On probabilities on the closed convex Euclidean domain Omega, SHK = arccos(1 - HK^2/2) = 2 arcsin(HK/2) is a complete geodesic metric bounded by pi/2. HK <= SHK <= pi HK/(2 sqrt(2)). The squared distance of r0^2 nu0 and r1^2 nu1 obeys the cone formula for nonnegative radii. Between distinct probabilities, normalisation and reparametrisation identify HK and SHK geodesics in both directions. SHK metrises narrow convergence, and P(X) is compact for compact X.

Lean: `Sec2.shk_project_hk_geodesic`, `Sec2.shk_lift_to_hk_geodesic`, `Sec2.shk_geodesicSpace_closed_convex`, `SHKMeasure.metricTopology_eq_narrowTopology`

Depends on: `S1`, `S2`, `S3.geo`, `S3.top`

### `prelim:tg` — Transport–growth pairs (Lemma 2.7)

(i) If mu_i = (T_i)#(q_i^2 eta) for Borel maps on a Polish space and q_i in L^2(eta), then HK^2(mu0,mu1) <= ∫ [q0^2 + q1^2 - 2 q0 q1 cos_{pi/2}|T0 - T1|] d eta (2.11); (ii) the split-source bound (2.12) for mu0 = sum of finitely many alpha_i; (iii) for mu0 = rho0 L on X with rho0 > 0 a.e. and any mu1 in M(X) there are Borel T: X -> X, q: X -> [0,inf) with mu1 = T#(q^2 mu0) and HK^2(mu0,mu1) = ∫ [1 + q^2 - 2 q cos_{pi/2}|T(x) - x|] d mu0 (2.13); for mu1 = 0 take q = 0, T = id.

Lean: `Sec2.prelim_tg_optimal`

Depends on: `E11`, `R2.2`

### `prelim:LMS.suff` — LMS criterion, sufficiency (first half of Theorem 2.11)

Omega in R^d closed convex with nonempty interior, bounded if e0 = -inf; E: [0,inf) -> R convex, continuous at 0, E(0)=0; lambda real. If N_{lambda,E} is convex on (0,inf)^2 and rho -> (d-1) N_{lambda,E}(rho,gamma) is non-increasing, then the relaxed energy is strongly geodesically lambda-convex on (M(Omega),HK).

Lean: `lmsSufficiency_relaxedEnergy_of_bounded_or_slopeZero`, `Sec2.stronglyGeodesicallyConvex_hk_of_subsingleton`, `prelim_LMS_relaxedEnergy_of_bounded_or_slopeZero`

Depends on: `LMS23.T7.2`, `R6`, `S2`

### `prelim:LMS.nec` — LMS criterion, necessity (second half of Theorem 2.11)

Same Omega and E; if moreover E in C^2((0,inf)) and the relaxed energy is weakly geodesically lambda-convex on (M(Omega),HK), then N_{lambda,E} is convex and rho -> (d-1) N_{lambda,E} is non-increasing.

Lean: `prelim_LMS_relaxedEnergy_subdomain`, `prelim_LMS_relaxedEnergy_of_bounded_or_slopeZero`, `Sec2.prelim_lms_necessity_zeroDim`

Depends on: `S2`, `ex:reduced`, `nc:LMS-pointwise`, `prelim:energy`

### `prelim:LMS` — LMS criterion (Theorem 2.11)

Both directions: see prelim:LMS.suff (sufficiency, no smoothness of E, quoted from LMS23 Thm 7.2 and formalised) and prelim:LMS.nec (necessity under weak convexity, for E in C^2((0,inf)), proved in Appendix C). Omega closed convex with nonempty interior, bounded if e0 = -inf; E convex, continuous at 0, E(0)=0.

Lean: `prelim_LMS_relaxedEnergy_of_bounded_or_slopeZero`

Depends on: `prelim:LMS.nec`, `prelim:LMS.suff`

### `prelim:normalise` — Restriction to a subdomain (Lemma 2.20)

For closed Omega' in Omega, HK and SHK restrict isometrically to measures on Omega', the set of such measures is closed, energies agree, and EVI on Omega' is EVI on Omega with observers on Omega'.

Lean: `Sec2.prelim_normalise_subdomain_dist`, `HKMeasure.isClosedEmbedding_extend`, `SHKMeasure.isClosedEmbedding_extend`, `relaxedEnergy_extend`, `Sec2.prelim_normalise_hk_evi`, `Sec2.prelim_normalise_shk_evi`

Depends on: `E7`, `prelim:energy`

### `prelim:split` — Plan splitting (2.37) and far-cut inequality (2.38) (Lemma 2.22)

For an optimal LET plan and a Borel set F the squared distance splits over the pieces (2.36); the far-cut inequality bounds the change of HK^2 when the target mass in F is removed.

Lean: `hkDistance_sq_split_of_minimizes`, `hkDistance_farCut_sq`

Depends on: `E4`, `E6`

### `prelim:far` — Far target mass (Corollary 2.23)

If mu0 is concentrated at distance >= pi/2 from F then HK^2(mu0, mu) = HK^2(mu0, mu|_{F^c}) + mu(F).

Lean: `hkDistance_farTarget_sq`

Depends on: `E5`, `prelim:split`

### `prelim:trunc` — Truncation to balls (Lemma 2.21)

Write eps for the mass outside the closed ball. The squared HK distance to the restriction is at most eps. For finite zero slope e0, its energy increases by at most max(-e0,0) eps, and restrictions recover finite-energy measures in distance and energy as R grows. For a probability with eps < 1, the SHK distance to the normalized restriction is at most arcsin(sqrt(eps)), which is at most (pi/2)sqrt(eps). When the zero and recession slopes are finite, its energy increases by at most (E'inf - e0) eps.

Lean: `Sec2.prelim_eq_truncHK`, `Sec2.prelim_trunc_recovery`, `Sec2.prelim_eq_truncSHK`, `Sec2.prelim_eq_truncEs`

Depends on: `E5`, `S1`, `prelim:energy`

### `nc:LMS-pointwise` — Pointwise necessity of the LMS condition under weak convexity (Theorem C.1)

d >= 1, Omega in R^d closed with nonempty interior, E: [0,inf) -> (-inf,inf] with E(0) = 0, a functional agreeing with the integral of E(rho) on bounded densities compactly supported in int Omega with values in {0} and a compact subset of int(dom E); weakly geodesically lambda-convex on (M(Omega),HK). Then at every c_* in an open interval where E is finite: (1) if E is differentiable there and E' at c_*, B_lambda(c_*) is positive semidefinite; (2) if d >= 2, E continuous there and differentiable at c_*, then c_* E'(c_*) - E(c_*) >= 0.

Lean: `QuadraticTest.nc_center_contradiction`, `Sec4.nc_LMS_pointwise_Bform`, `QuadraticTest.nc_LMS_pointwise_shear`

Depends on: `nc:engine`

## Manuscript §3: from the cone to the sphere

### `tr:planar` — Planar sector lemma (Lemma 3.1)

A lower semicontinuous function on a planar sector of opening delta < pi that is Lambda-convex with radial derivative bounded by C restricts to a (Lambda - C)-convex function on the unit arc.

Lean: `tr_planar`

### `tr:T1` — Transfer of convexity from HK to SHK (Theorem 3.2)

If E is HK-lsc and strongly geodesically Lambda-convex on (M(Omega),HK), and D_r E <= C along an SHK geodesic nu of finite energy, then E is (Lambda - C)-convex along nu.

Lean: `Sec3.tr_T1_measures`, `Sec3.tr_T1_HK`, `Sec3.tr_T1`

Depends on: `S2`, `tr:planar`

### `tr:lift.unique` — Lift of a given SHK geodesic and its uniqueness (the Lean part of Lemma 3.4)

On a metric cone, for radii r0, r1 > 0 and base points at angular distance in (0,pi): (a) a supplied geodesic of the base (an SHK geodesic) lifts through the planar sector to a geodesic of the cone (an HK geodesic) with the stated radius; (b) if the cone geodesic between the scaled endpoints is unique, then there is at most one base geodesic between the two points.

Lean: `tr_lift_unique`, `isGeodesicBetween_lift`

Depends on: `S2`

### `tr:lift` — Unique geodesics on the cone and on the sphere (Lemma 3.4)

mu0, mu1 in M(Omega) nonzero and not proportional, m_i = mu_i(Omega), nu_i = mu_i/m_i, delta = SHK(nu0,nu1) in (0,pi/2], z(t) = (1-t) sqrt(m0) + t sqrt(m1) e^{i delta} = |z(t)| e^{i theta(t)}. Then theta is continuous and increasing from 0 to delta and |z(1) - z(0)| = HK(mu0,mu1). If there is only one HK geodesic Gamma from mu0 to mu1, then there is only one SHK geodesic sigma from nu0 to nu1, and Gamma_t(Omega) = |z(t)|^2, sigma(theta(t)/delta) = Gamma_t/Gamma_t(Omega) for t in [0,1]. One direction only: uniqueness on the cone gives uniqueness on the sphere.

Lean: `Sec3.tr_lift_measures`, `Sec3.tr_lift_chord_angle`, `Sec2.shkPositiveGeodesicEquiv`, `Sec2.shkPositiveGeodesicEquiv_normalize`

Depends on: `G3`, `S2`, `S3.geo`, `tr:lift.unique`

### `tr:global` — Energies with finite recession slope (Corollary 3.6)

E convex, continuous at 0, E(0)=0, E'_inf < inf; Omega bounded or e0 > -inf. If the relaxed energy is strongly geodesically Lambda-convex on (M(Omega),HK), then it is strongly geodesically (Lambda - 2 E'_inf)-convex on (P(Omega),SHK).

Lean: `Sec3.tr_global_relaxedEnergy_finite`, `Sec3.tr_global_relaxedEnergy_ball`

Depends on: `P3.1`, `prelim:energy`, `prelim:lsc`, `tr:T1`

### `P3.6` — Scalar LMS condition for sums of positive powers

For every d >= 1, alpha_i >= 0 and m_i >= 1 the density sum alpha_i c^{m_i} satisfies LMSCondition d 0.

Lean: `Sec4.lmsCondition_positivePower_sum`

### `tr:powers` — Power energies are semiconvex on sublevels of SHK (Theorem 3.8)

Lean theorem Sec8.tr_powers_subdomain. Hypotheses: V a finite-dimensional real inner-product space with its Borel sets and 1 <= dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed); finitely many coefficients alpha_i >= 0 and exponents p_i >= 1, with at least one index such that alpha_i > 0 and p_i > 1; a real P with p_i <= P for all i; E(c) = sum_i alpha_i c^{p_i}; the energy is the relaxed energy of E for the reference induced by m on Omega, on the finite measures on Omega (equal to ∫ E(rho) dm, possibly +inf, on absolutely continuous measures and to +inf otherwise: powerRelaxedEnergy_eq_integral). Conclusion: for every GIVEN SHK geodesic gamma in the probabilities on Omega and every real c with energy(gamma_0) <= c and energy(gamma_1) <= c: (i) energy(gamma_t) <= 2^P c for all t in [0,1]; (ii) the energy is lambda_c-convex along gamma with lambda_c = -P 2^{P+1} c. The printed theorem (alpha_i > 0, p_i > 1, P = p = max p_i, c = the larger endpoint energy, Omega closed convex with nonempty interior) is a special case, as is its last sentence on a single power c^m. Companion theorems: lmsSufficiency_powerRelaxedEnergy_subdomain (LMSSufficiency (dim V) E for this energy) and powerSphere_subdomain (for nonempty Omega: the structure PowerSphere, i.e. the convexity hypothesis of Section 8). Not part of the statement: existence of geodesics.

Lean: `Sec8.tr_powers_subdomain`, `Sec8.powerSphere_subdomain`, `Sec8.lmsSufficiency_powerRelaxedEnergy_subdomain`, `Sec8.tr_powers_on_measures_of_lms`, `Sec8.tr_powers_on_measures_of_lms_ball`

Depends on: `P3.6`, `R6`, `S1`, `S2`, `X3`, `prelim:LMS.suff`, `prelim:energy`, `prelim:lsc`, `prelim:normalise`, `tr:T1`

### `tr:negpowers` — Negative powers: uniform convexity on sublevels (Proposition 3.9)

Lean theorems of Inst/Sec4/NegativePowerEnergy.lean. Hypotheses: V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V on which the measure induced by m is FINITE (not assumed convex, no interior assumed); (d, q) in the range (3.9): d = 1 and 1/3 <= q <= 1/2, or d = 2 and q = 1/2; E_q(mu) = -∫ rho^q dm, rho the density of the absolutely continuous part of mu: a real number for every finite measure mu on Omega, equal to the relaxed energy of the density -c^q (the singular part contributes 0 because the recession slope is 0). (1) E_q is strongly geodesically 0-convex on (HKMeasure Omega, HK), i.e. along every given HK geodesic. (2) For every GIVEN SHK geodesic gamma in the probabilities on Omega, with M = max{E_q(gamma_0), E_q(gamma_1)}: E_q(gamma_t) <= M for all t in [0,1]; -2qM >= 0; and E_q is lambda-convex along gamma with lambda = -2qM = 2q min{∫ rho_0^q dm, ∫ rho_1^q dm}. (3) E_q is strongly geodesically 0-convex on (SHKMeasure Omega, SHK). (4) For c > 0 and every given SHK geodesic with E_q(gamma_0) <= -c and E_q(gamma_1) <= -c: E_q(gamma_t) <= -c for all t in [0,1], and E_q is 2qc-convex along gamma. Supporting theorems: -|Omega|^{1-q} mu(Omega)^q <= E_q(mu) <= 0; E_q(a mu) = a^q E_q(mu); the radial derivative of E_q at a probability nu is 2q E_q(nu). Not part of the statement: existence of geodesics; anything outside the range (3.9).

Lean: `EVIPaper/Inst/Sec4/NegativePowerEnergy.lean`, `Sec4.tr_negpowers_on_measures`, `Sec4.tr_negpowers_hk_on_measures`, `Sec4.tr_negpowers_shk_on_measures`, `Sec4.tr_negpowers_sublevel_on_measures`, `Sec3.tr_negpowers`

Depends on: `R6`, `S1`, `S2`, `X3`, `prelim:LMS.suff`, `prelim:energy`, `prelim:lsc`, `tr:T1`

### `tr:geo-unique` — Far-apart supports: distance and unique HK geodesic (Lemma 3.10)

If dist(supp mu0, supp mu1) > pi/2 then HK^2 = m0 + m1 and the only geodesic is the reaction curve (1-t)^2 mu0 + t^2 mu1.

Lean: `HKMeasure.reaction_of_strictly_separated_supports`

Depends on: `E4`, `E5`, `E6`, `M2`, `prelim:far`

### `tr:geo-unique-shk` — Far-apart supports on the sphere (Corollary 3.11)

For probabilities with supports more than pi/2 apart SHK = pi/2 and the only SHK geodesic is cos^2(theta) nu0 + sin^2(theta) nu1.

Lean: `SHKMeasure.reaction_of_strictly_separated_supports`

Depends on: `S2`, `tr:geo-unique`, `tr:lift.unique`

### `tr:necessary` — Necessary condition on large domains (Theorem 3.13)

X in R^d compact and convex with nonempty interior, diam X > pi/2, reference measure Lebesgue restricted to X; E convex with E(0)=0 and finite right derivative e0 at 0. If the relaxed energy is weakly geodesically lambda-convex on (P(X),SHK) for some real lambda, then E'_inf < inf and lambda <= 2(e0 - E'_inf) <= 0; lambda = 0 only for E(c) = e0 c.

Lean: `SHKMeasure.necessary_on_compact_convex`

Depends on: `prelim:energy`, `tr:geo-unique-shk`

### `tr:consequences` — From the LMS condition to both spaces (Corollary 3.14)

Setting (Lean): V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed), with the reference measure induced by m; the energy is the relaxed energy of the density (integral over the absolutely continuous part, the negative part subtracted, plus F'_inf times the singular mass) on the finite Borel measures on Omega (HKMeasure Omega, metric HK) and its restriction to the probabilities (SHKMeasure Omega, metric SHK). 'Strongly geodesically k-convex' means k-convex along every GIVEN constant-speed geodesic joining two points of finite energy. Hypotheses for (i), (ii) (theorems tr_consequences_relaxedEnergy and tr_consequences_relaxedEnergy_of_slopeInf_ne_top): 0 < d; F: R -> R an energy density (convex on [0,inf), F(0) = 0, continuous at 0, real-valued); the reference measure on Omega is finite or e0 = slopeZero F > -inf; the scalar LMS condition LMSCondition d lambda F. (i) The energy is strongly geodesically lambda-convex on (HKMeasure Omega, HK). (ii) For every real L >= E'_inf = slopeInf F, its restriction is strongly geodesically (lambda - 2L)-convex on (SHKMeasure Omega, SHK); if E'_inf < inf this holds with L = E'_inf, i.e. with the constant lambda - 2 E'_inf. (iii) (theorem SHKMeasure.not_weaklyConvex_above_sharp_rate, in a different setting) Y a finite-dimensional real normed space with its Borel sets, m an additive Haar measure, K a compact convex subset of Y with nonempty interior and diam K > pi/2, F an energy density with e0 > -inf AND E'_inf < inf, Lambda = 2 e0: for every real lam > Lambda - 2 E'_inf = 2(e0 - E'_inf) the energy is NOT weakly geodesically lam-convex on (SHKMeasure K, SHK). Not part of the statement: existence of geodesics.

Lean: `tr_consequences`, `Sec4.tr_consequences_relaxedEnergy`, `Sec4.tr_consequences_relaxedEnergy_of_slopeInf_ne_top`, `SHKMeasure.not_weaklyConvex_above_sharp_rate`

Depends on: `P4`, `R6`, `X3`, `prelim:LMS.suff`, `prelim:normalise`, `tr:global`, `tr:necessary`

### `tr:rigidity` — Rigidity for negative powers (Theorem 3.16)

X in R^d compact convex with nonempty interior, diam X > pi/2, 0 < q < 1, E_q = -∫ rho^q. Equivalent: (1) E_q is weakly geodesically lambda-convex on (P(X),SHK) for some real lambda; (2) E_q is strongly geodesically 0-convex there; (3) d=1 and 1/3 <= q <= 1/2, or d=2 and q=1/2.

Lean: `Sec4.Rigidity.tr_rigidity_on_measures`, `Sec4.Rigidity.tr_rigidity_not_weak_on_measures`, `Sec4.Rigidity.tr_rigidity_integrated_defect`, `Sec3.RigidityDilution.weak_chord_at_common_midpoint`, `Sec4.Rigidity.tr_rigidity_reservoir`, `Sec4.tr_negpowers_shk_on_measures`, `SHKMeasure.not_weaklyConvex_neg_rpow`, `Sec4.Rigidity.tr_rigidity_radial_data`, `exists_optimal_midpoint_coneTriple`, `PhysicalCone.cone_midpoint_unique_subtype`, `Sec4.negPowerEnergy_normalized_reservoir`

Depends on: `S2`, `S3.geo`, `ex:reduced`, `nc:LMS-pointwise`, `nc:engine`, `tr:lift.unique`, `tr:negpowers`

### `nc:engine` — Test measures, optimal plans and midpoints (Proposition B.5)

d >= 1, Omega in R^d closed with nonempty interior, B(x_*, 2r_*) in int Omega, 9 r_* < 2 pi, c_* > 0, (c_1,c_2) containing c_*, alpha real, M symmetric with |M|_op <= 1/4, nondegeneracy and density range at v = 0. For small r_1 the maps T_s (s = 0, 1/2, 1) are C^1 diffeomorphisms near x_*, the test measures Gamma_s = (T_s)_#(c_* |w_s|^2 Leb on the closed ball K_1) have densities that are continuous on the compact set K_s = T_s(K_1) with values in (c_1,c_2) there and zero outside K_s, and the pulled-back energy formula (E real-valued, locally bounded and Borel on (c_1,c_2), E(0)=0, functional agreeing with the integral on the prescribed class of densities); with or without a reservoir eta at distance > pi/2, HK^2(Gamma_0^eps, Gamma_1^eps) = eps D^2, every optimal cone plan is concentrated on three explicit sets, and every HK geodesic from Gamma_0^eps to Gamma_1^eps has midpoint Gamma_{1/2}^eps.

Lean: `QuadraticTest.nc_engine_openBand`, `QuadraticTest.nc_engine`, `QuadraticTest.graph_optimal`, `QuadraticTest.graph_midpoint_realized`

Depends on: `E4`, `M2`

## Manuscript §4: new convex energies (scalar criterion)

### `ex:reduced` — Reduced form of the LMS condition (Proposition 4.1)

For d >= 1, E in C([0,inf)) ∩ C^2(0,inf), E(0)=0, lambda real. (a) rho -> (d-1) N(rho,gamma) is non-increasing for every gamma iff (d-1) R(u) >= 0 for all u > 0. (b) N is convex on (0,inf)^2 iff B_lambda(u) is positive semidefinite for all u, i.e. Q >= 0, F_lambda >= 0 and A + u(2E' - lambda)/4 >= 0. Hence the LMS condition is (d-1)R >= 0 together with the three inequalities; for convex E with E(0)=0 the condition (d-1)R >= 0 is automatic.

Lean: `ex_reduced_iff`, `ex_reduced_iff_of_convex`, `ex_reduced_a_iff`, `ex_reduced_b_iff`

### `ex:Cd` — One-function form (Proposition 4.2)

E in C([0,inf)) ∩ C^2(0,inf), E(0)=0, E(c) = s^{d-1} G(s) with s = c^{1/d}, P = sG' - G: explicit formulas for E', R, Q and F_lambda in terms of G. Consequently, if E is convex and G'' > 0 on (0,inf), then E satisfies the LMS condition with constant lambda iff s^2 G''[d^2 s(2G' - lambda) - 2(d-2)(d+1)P] >= (d-2)^2 P^2 for all s > 0.

Lean: `ex_Cd`, `ex_Cd_necessary`, `ex_Cd_iff`

Depends on: `ex:reduced`

### `ex:d2.scalar` — d = 2: scalar equivalence (Lean part of Theorem 4.3)

d = 2, E in C([0,inf)) ∩ C^2(0,inf) convex with E(0)=0, G(s) = E(s^2)/s. Then E satisfies the LMS condition with constant lambda iff G is convex on (0,inf) and 2G'(s) >= lambda for all s > 0.

Lean: `ex_d2`, `ex_d2_necessary`, `ex_d2_iff`, `ex_d2_iff_density`

Depends on: `ex:Cd`, `ex:reduced`

### `ex:Kd.scalar` — Sufficient criterion: scalar statement (Lean part of Theorem 4.6)

d >= 1, E in C([0,inf)) ∩ C^2(0,inf) convex, E(0)=0, e0 > -inf, and u^2 E''(u) >= kappa_d (u E'(u) - E(u)) for all u > 0 with kappa_d = (3d-2)/(2(d+2)). Then E satisfies the LMS condition with constant lambda = 2 e0.

Lean: `ex_Kd`, `Bform_sos`

Depends on: `ex:reduced`

### `ex:mixture.scalar` — Mixtures: scalar statement (Lean part of Proposition 4.9)

E satisfies the LMS condition with constant Lambda and e0, E'_inf are finite; m a finite positive Borel measure on (0,inf). Then bar E(c) = ∫ a E(c/a) m(da) is finite, convex, continuous, bar E(0)=0, satisfies the LMS condition with constant Lambda |m|, and bar E'(0+) >= e0 |m|, bar E'_inf <= E'_inf |m|.

Lean: `ex_mixture`, `ex_mixture_paper`, `slopeZero_mixture_ge`, `slopeInf_mixture_le`

Depends on: `ex:dilation`

### `ex:bernstein.scalar` — Complete Bernstein class: scalar statement (Lean part of Theorem 4.11)

d >= 1, m a finite positive Borel measure on (0,inf), beta >= 0, f(s) = beta s + ∫ b s/(b+s) m(db), E(c) = -c^{(d-1)/d} f(c^{1/d}). Then E is convex, E(0)=0, e0 = -beta - |m|, E'_inf = -beta, and E satisfies the LMS condition with constant 2 e0 = -2(beta + |m|).

Lean: `ex_bernstein`, `lmsCondition_bernstein`, `isEnergyDensity_bernstein`, `slopeZero_bernstein`

Depends on: `ex:dilation`, `ex:kernel`, `ex:mixture.scalar`

### `ex:shifted.scalar` — Shifted powers: scalar statements (Lean part of Theorem 4.15)

d >= 1, a = (d-1)/d, 0 < q < 1, E_q(c) = 1 - (1+c)^q. (a) For a < q < 1, b = max{0, (1/4 - q/d)/(q - a)}, L_* = q max{1,b}: LMS condition with constant -2 L_*. (b) L_* = q iff q >= q_d = (5d-4)/(4d+4); for q_d <= q < 1 the constant is -2q (including d = 2, q = 1/2); nonempty exactly for 1 <= d <= 7. (c) For d = 1 and every q in (0,1): constant -2q.

Lean: `ex_shifted_a`, `ex_shifted_b`, `ex_shifted_c`, `Lstar_eq_iff`, `qd_values`

Depends on: `ex:reduced`

### `ex:d1.scalar` — Two examples for d = 1: scalar statements (Lean part of Proposition 4.19)

d = 1. (a) E(c) = -arctan c satisfies the LMS condition with constant -2 (e0 = -1, E'_inf = 0). (b) E(c) = sqrt(1+c^2) - 1 satisfies it with constant 0 (e0 = 0, E'_inf = 1).

Lean: `ex_d1_arctan`, `ex_d1_sqrt`

Depends on: `ex:reduced`

### `ex:d2` — Complete description for d = 2 (Theorem 4.3)

d = 2. Let E be continuous and convex on [0,inf), C^2 on (0,inf), with E(0) = 0. Set G(s) = E(s^2)/s for s > 0. The recession slope of E equals the limit G'(inf). A real scalar LMS constant exists exactly when G is convex and inf G' > -inf. In that case the admissible constants are precisely lambda <= 2 inf G' = 2G'(0+). For the measure conclusion take a closed convex domain in R^2 with nonempty interior and Lebesgue reference, bounded if e0 = -inf. If G is convex and Lipschitz, the relaxed energy is strongly geodesically 2G'(0+)-convex on HK and 2(G'(0+) - G'(inf))-convex on SHK. The stated SHK constant is zero exactly when E(c) = -alpha sqrt(c) + beta c for all c >= 0, with alpha >= 0 and beta real. The Lean measure theorem allows any closed subset of a two-dimensional real inner-product space with restricted Haar measure if the reference measure is finite or e0 > -inf.

Lean: `Sec4.ex_d2_relaxedEnergy_endpoints`, `Sec4.ex_d2_lms_iff_inf`, `Sec4.ex_d2_greatest_lms`, `Sec4.ex_d2_recession_limit`, `Sec4.ex_d2_endpoint_limits`, `Sec4.ex_d2_zero_iff_sqrt_density`, `Sec4.ex_d2_relaxedEnergy`, `Sec4.NonsmoothSecants.lms_iff_secants`, `Sec4.NonsmoothSecants.greatest_lms`, `Sec4.NonsmoothSecants.recession`, `Sec4.NonsmoothSecants.zero_iff_sqrt`, `Sec4.NonsmoothSecants.measure_rates`

Depends on: `ex:Cd`, `ex:d2.scalar`, `ex:reduced`, `tr:consequences`

### `ex:Kd` — Sufficient criterion in every dimension (Theorem 4.6)

Setting (Lean): V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed), with the reference measure induced by m; the energy is the relaxed energy of the density (integral over the absolutely continuous part, the negative part subtracted, plus F'_inf times the singular mass) on the finite Borel measures on Omega (HKMeasure Omega, metric HK) and its restriction to the probabilities (SHKMeasure Omega, metric SHK). 'Strongly geodesically k-convex' means k-convex along every GIVEN constant-speed geodesic joining two points of finite energy. Hypotheses (theorem ex_Kd_relaxedEnergy): 0 < d; F an energy density (convex on [0,inf), F(0) = 0, continuous at 0, real-valued) with e0 = slopeZero F > -inf; functions F1, F2 with F'(c) = F1(c) and F1'(c) = F2(c) at every c > 0 (two pointwise derivatives; continuity of the second derivative is not assumed); c^2 F2(c) >= kappa_d (c F1(c) - F(c)) for all c > 0, with kappa_d = (3d-2)/(2(d+2)). Conclusions: F satisfies the LMS condition with lambda = 2 e0 (the scalar theorem ex_Kd, node ex:Kd.scalar); the energy is strongly geodesically 2 e0-convex on (HKMeasure Omega, HK); and if E'_inf = slopeInf F < inf, it is strongly geodesically 2(e0 - E'_inf)-convex on (SHKMeasure Omega, SHK). Sharpness of the constant on SHK: on every compact convex subset K of a finite-dimensional real normed space with nonempty interior and diam K > pi/2 (induced Haar reference), for e0 > -inf and E'_inf < inf, the energy is not weakly geodesically lam-convex for any lam > 2(e0 - E'_inf); this is tr:consequences (iii) applied to F, with no declaration of its own. Not part of the statement: existence of geodesics.

Lean: `Sec4.ex_Kd_relaxedEnergy`

Depends on: `X3`, `ex:Kd.scalar`, `ex:reduced`, `prelim:energy`, `prelim:normalise`, `tr:consequences`

### `ex:bernstein` — Complete Bernstein class (Theorem 4.11)

d >= 1, m a finite positive Borel measure on (0,inf), beta >= 0, f(s) = beta s + ∫ b s/(b+s) m(db), E(c) = -c^{(d-1)/d} f(c^{1/d}). Then E is convex, E(0)=0, E in C^1([0,inf)), e0 = -beta - |m|, E'_inf = -beta, -beta - |m| <= E' <= -beta, LMS condition with constant 2 e0; hence constant -2(beta+|m|) on HK and the sharp constant -2|m| on SHK.

Lean: `Sec4.contDiffOn_bernstein`, `Sec4.derivWithin_bernstein_bounds`, `Sec4.hasDerivWithinAt_bernstein_zero`, `Sec4.tendsto_deriv_bernstein_atTop`, `Sec4.hasDerivWithinAt_bernsteinProfile_zero`, `Sec4.bernstein_eq_profile`, `Sec4.ex_bernstein_relaxedEnergy`, `SHKMeasure.not_weaklyConvex_bernstein_above_neg_two_mass`

Depends on: `ex:bernstein.scalar`, `ex:dilation`, `ex:kernel`, `ex:mixture`, `tr:consequences`

### `ex:shifted` — Shifted powers 1 - (1+c)^q (Theorem 4.15)

Setting (Lean): V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed), with the reference measure induced by m; the energy is the relaxed energy of the density (integral over the absolutely continuous part, the negative part subtracted, plus F'_inf times the singular mass) on the finite Borel measures on Omega (HKMeasure Omega, metric HK) and its restriction to the probabilities (SHKMeasure Omega, metric SHK). 'Strongly geodesically k-convex' means k-convex along every GIVEN constant-speed geodesic joining two points of finite energy. Hypotheses (theorem ex_shifted_relaxedEnergy): 0 < d, 0 < q < 1, F_q(c) = 1 - (1+c)^q (e0 = -q, E'_inf = 0). With a = (d-1)/d, L_* = q max{1, b}, b = max{0, (1/4 - q/d)/(q - a)} (Lean: Lstar d q) and q_d = (5d-4)/(4d+4): (a) if a < q, the energy is strongly geodesically (-2 L_*)-convex on (HKMeasure Omega, HK) and on (SHKMeasure Omega, SHK); (b) if q_d <= q, it is strongly geodesically (-2q)-convex on both; (c) if d = 1, it is strongly geodesically (-2q)-convex on both. The scalar clauses of the printed theorem (the LMS conditions in (a), (b), (c); L_* = q iff q >= q_d; the values q_1, ..., q_7 and q_d >= 1 for d >= 8) are the node ex:shifted.scalar. Sharpness of -2q on SHK (theorem not_weaklyConvex_shifted_above_neg_two_mul, for 0 <= q < 1): on every compact convex subset K of a finite-dimensional real normed space with nonempty interior and diam K > pi/2 (induced Haar reference), the energy is not weakly geodesically lam-convex for any lam > -2q. Not part of the statement: existence of geodesics.

Lean: `Sec4.ex_shifted_relaxedEnergy`, `SHKMeasure.not_weaklyConvex_shifted_above_neg_two_mul`

Depends on: `X3`, `ex:bernstein`, `ex:reduced`, `ex:shifted.scalar`, `ex:stieltjes`, `prelim:energy`, `prelim:normalise`, `tr:consequences`

### `ex:dilation` — Dilation invariance (Lemma 4.8)

For E_a(c) = a E(c/a): N_{lambda,E_a}(rho,gamma) = N_{lambda,E}(a^{1/d} rho, gamma); the LMS condition is dilation invariant.

Lean: `Nfun_dilation`, `LMSCondition.dilation`

### `ex:mixture` — Mixtures (Proposition 4.9)

Setting (Lean): V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed), with the reference measure induced by m; the energy is the relaxed energy of the density (integral over the absolutely continuous part, the negative part subtracted, plus F'_inf times the singular mass) on the finite Borel measures on Omega (HKMeasure Omega, metric HK) and its restriction to the probabilities (SHKMeasure Omega, metric SHK). 'Strongly geodesically k-convex' means k-convex along every GIVEN constant-speed geodesic joining two points of finite energy. Hypotheses (theorem ex_mixture_relaxedEnergy): 0 < d; F an energy density (convex on [0,inf), F(0) = 0, continuous at 0, real-valued) with the LMS condition LMSCondition d Lambda F, e0 = slopeZero F > -inf and E'_inf = slopeInf F < inf; sigma a finite Borel measure on R with a > 0 for sigma-almost every a, |sigma| its total mass; bar F(c) = ∫ a F(c/a) sigma(da). Scalar conclusions (theorem ex_mixture_paper, node ex:mixture.scalar): bar F is an energy density (real-valued, convex, bar F(0) = 0, continuous at 0), satisfies the LMS condition with constant Lambda |sigma|, and bar F'(0+) >= e0 |sigma|, bar F'_inf <= E'_inf |sigma|. Conclusions for measures: the relaxed energy of bar F is strongly geodesically (Lambda |sigma|)-convex on (HKMeasure Omega, HK) and strongly geodesically ((Lambda - 2 E'_inf) |sigma|)-convex on (SHKMeasure Omega, SHK). Not part of the statement: existence of geodesics.

Lean: `Sec4.ex_mixture_relaxedEnergy`

Depends on: `X3`, `ex:dilation`, `ex:mixture.scalar`, `prelim:energy`, `prelim:normalise`, `tr:consequences`

### `ex:kernel` — The kernel K_d (Proposition 4.10)

K_d(c) = -c/(1 + c^{1/d}) is convex with K_d(0)=0, -1 <= K_d' < 0, and satisfies the LMS condition with constant -2 in every dimension d >= 1, with explicit Q and F_{-2}.

Lean: `ex_kernel`, `Qq_kernel`, `Fq_kernel`

Depends on: `ex:Cd`

### `ex:stieltjes` — Stieltjes representation of (1+s)^q - 1 (Lemma 4.12)

For 0 < q < 1 and s >= 0: (1+s)^q - 1 = ∫_1^inf b s/(b+s) m_q(db), where m_q(db) = (sin(pi q)/pi) (b-1)^q / b^2 db on (1,inf) has total mass q (theorems stieltjes_power_measure, stieltjesPowerMeasure_real_univ). Moreover log(1+s) = ∫_1^inf b s/(b+s) db/b^2, and b^{-2} db on (1,inf) has total mass 1 (stieltjes_log_measure, stieltjesLogMeasure_real_univ). Also in Lean: with these two measures in the Bernstein family, the scalar LMS condition for Example 4.13(b) with constant -2 and (c) with constant -2q, in every dimension n >= 1 (lmsCondition_ex_bern_log, lmsCondition_ex_bern_power).

Lean: `Sec4.Stieltjes.stieltjes_power_measure`, `Sec4.Stieltjes.stieltjesPowerMeasure_real_univ`, `Sec4.Stieltjes.stieltjes_log_measure`, `Sec4.Stieltjes.stieltjesLogMeasure_real_univ`

### `ex:counter` — Failure of the constant -2q near the critical exponent (Proposition 4.17)

For every d >= 3 and q = (d-1)/d, the reduced determinant F_lam of E_q(c) = 1-(1+c)^q tends to -inf as u -> inf, for every real lam (theorem ex_counter_tendsto; the manuscript states it for lam = -2q). Hence there is eps > 0, depending on d, such that for every q in [(d-1)/d, (d-1)/d + eps) the function E_q does not satisfy the scalar LMS condition in dimension d with constant -2q (theorem ex_counter_all). For d = 3, q = 2/3: the explicit formula (4.x) for F_{-4/3}(t^3-1) (ex_counter_formula), its negative value at t = 100 (ex_counter_neg) and the failure of the LMS condition (ex_counter_boundary).

Lean: `Sec4.ex_counter_tendsto`, `Sec4.ex_counter_all`, `ex_counter_formula`, `ex_counter_neg`, `ex_counter_boundary`

Depends on: `ex:reduced`, `ex:shifted`

### `ex:d1` — Two examples for d = 1 (Proposition 4.19)

Setting (Lean): V a finite-dimensional real inner-product space with its Borel sets, d = dim V; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex or bounded, no interior assumed), with the reference measure induced by m; the energy is the relaxed energy of the density (integral over the absolutely continuous part, the negative part subtracted, plus F'_inf times the singular mass) on the finite Borel measures on Omega (HKMeasure Omega, metric HK) and its restriction to the probabilities (SHKMeasure Omega, metric SHK). 'Strongly geodesically k-convex' means k-convex along every GIVEN constant-speed geodesic joining two points of finite energy. Hypothesis: dim V = 1. (a) (theorem ex_d1_arctan_relaxedEnergy) F(c) = -arctan c: F satisfies the LMS condition in dimension 1 with constant -2 (scalar theorem ex_d1_arctan, node ex:d1.scalar; e0 = -1, E'_inf = 0); the energy is strongly geodesically (-2)-convex on (HKMeasure Omega, HK) and on (SHKMeasure Omega, SHK). (b) (theorem ex_d1_sqrt_relaxedEnergy) F(c) = sqrt(1+c^2) - 1: LMS condition with constant 0 (scalar theorem ex_d1_sqrt; e0 = 0, E'_inf = 1); the energy is strongly geodesically 0-convex on HK and (-2)-convex on SHK. Sharpness of -2 on SHK, for both densities (theorems not_weaklyConvex_arcE_above_neg_two, not_weaklyConvex_sqE_above_neg_two): on every compact convex subset K of a finite-dimensional real normed space with nonempty interior and diam K > pi/2 (induced Haar reference), the energy is not weakly geodesically lam-convex for any lam > -2. Not part of the statement: existence of geodesics.

Lean: `Sec4.ex_d1_arctan_relaxedEnergy`, `Sec4.ex_d1_sqrt_relaxedEnergy`, `SHKMeasure.not_weaklyConvex_arcE_above_neg_two`, `SHKMeasure.not_weaklyConvex_sqE_above_neg_two`

Depends on: `X3`, `ex:d1.scalar`, `ex:reduced`, `prelim:energy`, `prelim:normalise`, `tr:consequences`

## Interfaces: Lean obligations for measures

### `P4` — Interface IsInternalEnergy for each example class

Lean theorem isInternalEnergy_relaxedEnergy_subdomain. Hypotheses: V a finite-dimensional real inner-product space with its Borel sets and 0 < dim V; m an additive Haar measure on V; Omega a NONEMPTY closed subset of V (not assumed convex, no interior assumed); F: R -> R an energy density (convex on [0,inf), F(0) = 0, continuous at 0 from the right, real-valued); and either the measure induced by m on Omega is finite, or slopeZero F != -inf (e0 > -inf). Conclusion: the relaxed energy E of F on the finite Borel measures on Omega (HKMeasure Omega, singular term included) satisfies all six fields of IsInternalEnergy over the sphere of probabilities (SHKMeasure.sphere), in dimension dim V: (1) F is an energy density; (2) 1 <= dim V; (3) E is lower semicontinuous on (HKMeasure Omega, HK); (4) E > -inf everywhere; (5) LMSSufficiency (dim V) F E: for every real lambda, the scalar LMS condition with lambda implies that E is lambda-convex along every given HK geodesic joining two measures of finite energy; (6) for every real L >= F'_inf (slopeInf F) the radial growth bound with constant L on the cone over the probabilities.

Lean: `isInternalEnergy_relaxedEnergy_subdomain`

Depends on: `P3.1`, `R6`, `S1`, `X3`, `prelim:energy`, `prelim:lsc`, `prelim:normalise`

### `C→` — Interface: GeomHyp for HK and SHK on density-bounded sets

Lean instance of GeomHyp (kappa_j)(dens_j) for (M(X),HK) and (P(X),SHK).

Lean: `Sec5.cp_semiconc_hk_indexed`, `Sec5.cp_semiconc_shk_indexed`

Depends on: `cp:semiconc`

### `P5→` — Interface (d): MeasureInterface for HK and SHK on compact X

Lean terms of MeasureInterface for the relaxed energy of every admissible density (IsEnergyDensity E), on a compact subset K of a finite-dimensional real inner-product space with a finite reference measure that is positive on open sets: Sec5.compactHKMeasureInterface on (HKMeasure K, HK) and Sec5.compactSHKMeasureInterface on (SHKMeasure K, SHK). All fields are filled from proved theorems: density-bounded sets, semiconcavity (GeomHyp) on them, existence of steps for small time steps, invariance of the density classes up to a time horizon (one final class and one step cutoff for every starting measure of the class and every choice of successive minimisers), and recovery. No geodesic convexity enters the record.

Lean: `Sec5.compactHKMeasureInterface`, `Sec5.compactSHKMeasureInterface`

Depends on: `C→`, `E8`, `cp:density-hk`, `cp:density-shk`, `cp:exist`, `cp:recovery`

### `X4` — Assembly of the restricted flows on Omega_R inside the ambient space

Lean: package the flows on M(Omega_R), P(Omega_R) (from the compact theorem) as flows of the ambient energy with restricted observers, as the exhaustion interfaces require.

Lean: `Sec6.prelim_normalise_hk_flow`, `Sec6.prelim_normalise_shk_flow`, `Sec6.isEVIFlow_extendFlow`, `Sec6.isEVISolution_isometry_restrictTo_iff`, `Sec8.isSublevelSolution_isometry_restrictTo_iff`, `Sec8.sublevelFlow_extendFlow`, `Sec8.prelim_normalise_power_sublevel_flow`

Depends on: `prelim:normalise`

### `P6.3` — Interface: TightInterface for HK on closed convex Omega

Lean instance: far mass, cut, far-cut inequality, cut energy and compactness of tight sets for measures on Omega.

Lean: `Sec6.tightInterface_measure`

Depends on: `M5`, `prelim:lsc`, `prelim:split`

### `P6→` — Interface (d): HKExhaustion (flows on Omega_R, truncation, tightness)

Lean instance of HKExhaustion for the relaxed energy on M(Omega), Omega closed convex unbounded.

Lean: `Sec6.hkEuclideanExhaustion`

Depends on: `P5→`, `X4`, `hk:tight`, `prelim:normalise`, `prelim:trunc`

### `P7→` — Interface (d): SHKExhaustion

Lean instance of SHKExhaustion for the relaxed energy on P(Omega), Omega closed convex unbounded.

Lean: `Sec7.shkEuclideanExhaustion`

Depends on: `P5→`, `X4`, `shk:energy`, `shk:tight`

### `P8→` — Interface (d): PowerSphere and SubExhaustion

Lean instances for the power energies on P(Omega): nonnegativity, lsc, HK convexity, dilation, radial bound; sublevel flows on Omega_R, truncation estimate (8.13), tightness.

Lean: `Sec8.sub_powers_core_recovery`

Depends on: `P5→`, `X4`, `prelim:trunc`, `shk:tight`, `sub:growth`, `sub:resolvent`, `tr:powers`

## LMS sufficiency (R6) and its inputs

### `R6` — LMS sufficiency for the relaxed energy on measures (interface (b); LMS23 Thm 7.2 for real-valued densities)

Hypotheses: V a finite-dimensional real inner-product space with its Borel sets; m an additive Haar measure on V; Omega a closed subset of V (not assumed convex, no interior assumed); F: R -> R an energy density (IsEnergyDensity: convex on [0,inf), F(0) = 0, continuous at 0 from the right; real-valued); and either the measure induced by m on Omega is finite, or slopeZero F != -inf (the infimum of F(c)/c over c > 0 is finite). Conclusion (first theorem): LMSSufficiency (dim V) F E for the relaxed energy E(mu) = ∫ F(c)^+ dm - ∫ F(c)^- dm + F'_inf mu^sing(Omega) on the finite Borel measures on Omega (HKMeasure Omega) with their intrinsic HK metric, c the density of the absolutely continuous part, the singular term included (with inf * 0 = 0). Unfolded: for every real lambda, if 1 <= dim V and LMSCondition (dim V) lambda F holds (N_{lambda,F} convex on (0,inf)^2 and rho -> (d-1) N_{lambda,F}(rho,gamma) non-increasing), then E is strongly geodesically lambda-convex, i.e. lambda-convex along every GIVEN constant-speed HK geodesic joining two measures of finite energy. Second theorem: the same conclusion under 'Omega bounded or slopeZero F != -inf' (a closed bounded Omega is compact, so the induced measure is finite). Ambient chord theorem: on V itself, for a given geodesic gamma, 0 < dim V, LMSCondition (dim V) lambda F, 0 < s < 1, finite negative integrals at times 0, s, 1 and finite energies at times 0 and 1: E(gamma_s) <= (1-s) E(gamma_0) + s E(gamma_1) - (lambda/2) s (1-s) HK^2(gamma_0, gamma_1). Not part of the statement: existence of geodesics; extended-valued densities (LMS23 allows the value +inf); the converse implication (R7).

Lean: `EVIPaper/Inst/Sec2/LMSSufficiency.lean`, `EVIPaper/Found/E/HKGeodesicEnergy.lean`, `EVIPaper/Found/E/HKRayEnergy.lean`, `EVIPaper/Found/E/HKSingularEnergy.lean`, `EVIPaper/Found/E/HopfLaxEnergyAcBound.lean`, `EVIPaper/Found/E/HopfLaxEnergyChord.lean`, `EVIPaper/Found/E/HopfLaxEnergyEndpoint.lean`, `EVIPaper/Found/E/HopfLaxEnergyEndpointGeometry.lean`, `EVIPaper/Found/E/HopfLaxEnergyGrowth.lean`, `EVIPaper/Found/E/HopfLaxSpecificEnergyBound.lean`, `EVIPaper/Found/M/HKSpecificEnergy.lean`, `EVIPaper/Found/M/HKSpecificEnergyIntegral.lean`, `EVIPaper/Found/R/ConvexEndpointBounds.lean`, `lmsSufficiency_relaxedEnergy_subdomain`, `lmsSufficiency_relaxedEnergy_of_bounded_or_slopeZero`, `relaxedEnergy_geodesic_chord`, `rayEnergy_negative_ne_top`

Depends on: `E11`, `E5`, `E9`, `G0.6`, `LMS23.P7.1`, `LMS23.T7.2`, `R1.2`, `R2.2`, `R3.2`, `R3.3`, `R3.4`, `R3.5`, `R5.1`, `R5.3`, `R5.4`, `R5.5`, `R5.6`, `R5.7`, `X3`, `prelim:energy`, `prelim:lsc`, `prelim:normalise`

### `LMS23.T7.2` — LMS23 Theorem 7.2 (sufficiency) for real-valued densities: completed paper proof

For real-valued E: [0,inf) -> R convex, continuous at 0, with E(0)=0 (no smoothness; c_E = inf), N_{lambda,E} satisfying (1.25b,c) and Omega as in (7.4b), the relaxed energy is strongly lambda-convex along every HK geodesic: Steps 1, 3' and 4 of the completed paper proof (a working note of the project, not part of the paper).

Lean: `lmsSufficiency_relaxedEnergy_subdomain`

Depends on: `E7`, `G0.5`, `LMS23.P7.1`, `R3.1`, `R3.2`, `R3.3`, `R3.4`, `R3.5`, `R5.3`, `R5.4`, `R5.6`, `R5.7`, `S4`, `prelim:normalise`

### `LMS23.P7.1` — Scalar step: convexity of N along (7.3)-curves, nonsmooth E

For d >= 1, real lambda and real-valued E satisfying the LMS condition with that lambda (N_{lambda,E} convex on the positive quadrant and, for d >= 2, non-increasing in rho; no smoothness): t -> N_{lambda,E}(rho(t),gamma(t)) is convex on any open interval where the positive, pointwise twice differentiable curves satisfy LMS23 (7.3) (an equality for d = 1). Separately, if N_{0,E} is convex on the quadrant: c^{-2/(d+2)} E(c) is monotone, with the two-point estimate for 0 < x <= y, and E'_inf >= 0.

Lean: `EVIPaper.Sec2.LMSCurvature.convexOn_curve`, `EVIPaper.Sec2.LMSCurvature.weightedDensity_monotoneOn`

### `G0.5` — Unique geodesic from/to the zero measure

The only HK geodesic from 0 to mu1 is t^2 mu1 (and symmetrically).

Lean: `HKMeasure.eq_scaleRadius_of_geodesic_from_zero`, `HKMeasure.eq_scaleRadius_of_geodesic_to_zero`

Depends on: `tr:geo-unique`

### `G0.6` — Weak duality for HK at scale tau > 0

For finite measures mu, nu, tau > 0 and extended-real Borel potentials with phi1(y) <= phi0(x) + L_tau(d(x,y)) whenever d(x,y) < pi/2 and with both endpoint exponential integrals finite: the transformed potentials are integrable and the dual value is <= HK^2(mu,nu)/(2 tau). Weak direction of (2.34b) for real integrable potentials with the two endpoint sign conditions a.e.

Lean: `EVIPaper.hk_weak_duality_extended`

Depends on: `X3`

### `R1.1` — Borel dual attainment, optimal LET marginals and optimality conditions (repaired LMS23 Thms 2.12, 2.14)

Throughout: mu, nu finite Borel measures on X; tau > 0 where a scale appears; an ordinary plan is a finite measure gamma on X x X with first marginal gamma0 << mu and second marginal gamma1 << nu; the objective is KL(gamma0|mu) + KL(gamma1|nu) + ∫ cost d gamma; sigma0 = d gamma0/d mu, sigma1 = d gamma1/d nu (Radon–Nikodym representatives). Active support of mu = supp mu ∩ {open pi/2-neighbourhood of supp nu}; far support = supp mu minus that neighbourhood, so distance exactly pi/2 counts as far. (1) Existence (X a complete second-countable metric space with its Borel sets, tau > 0): there are Borel phi0, phi1: X -> [-inf,inf] with ∫ e^{2 tau phi0} d mu < inf, ∫ e^{-2 tau phi1} d nu < inf, phi1(y) <= phi0(x) - log cos(d(x,y))/tau for all x, y with d(x,y) < pi/2, both transformed potentials integrable, and HK^2(mu,nu)/(2 tau) = ∫ (1 - e^{-2 tau phi1})/(2 tau) d nu - ∫ (e^{2 tau phi0} - 1)/(2 tau) d mu (an optimal pair). Items (2)-(8) are on a second-countable pseudometric Borel space. (2) For gamma an ordinary plan minimising among ordinary plans: there are Borel A in supp mu, B in supp nu with mu(A^c) = nu(B^c) = 0; sigma0 finite on A, positive on A ∩ active, zero on A ∩ far (likewise sigma1 on B); cos^2(min{d(x,y), pi/2}) <= sigma0(x) sigma1(y) for every (x,y) in A x B; and for gamma-a.e. (x,y): x in A, y in B and equality. (3) With the same gamma, A, B and tau > 0: phi0 = (2 tau)^{-1} log sigma0 on A, +inf off A; phi1 = -(2 tau)^{-1} log sigma1 on B, -inf off B (log 0 = -inf) is an optimal pair in the sense of (1). (4) For tau > 0, any optimal pair and any minimising ordinary plan: e^{2 tau phi0} = sigma0 mu-a.e. and e^{-2 tau phi1} = sigma1 nu-a.e.; phi0 is a finite logarithm mu-a.e. on the active support and -inf mu-a.e. on the far support, phi1 finite nu-a.e. on its active support and +inf on its far support; gamma-a.e. d(x,y) < pi/2, both potentials are real and phi1(y) - phi0(x) = -log cos d(x,y)/tau; in the transformed variables u, v: -u < 1/(2 tau), v < 1/(2 tau) (both strict) and (1 + 2 tau u)(1 - 2 tau v) = cos^2 d. (5) Given a minimising ordinary plan gamma, tau > 0 and a Borel pair with finite factor integrals and the admissibility inequality of (1): the pair is optimal iff e^{2 tau phi0} = sigma0 mu-a.e. and e^{-2 tau phi1} = sigma1 nu-a.e. (6) Any two minimising ordinary plans have the same two marginals. (7) For a minimising ordinary plan: gamma0 and mu restricted to the active support are mutually absolutely continuous, and the singular part of mu with respect to gamma0 equals mu restricted to the far support (same for nu, gamma1); if there are r0, r1 <= pi/2 with nu(B(x,r0)) > 0 for every x in supp mu and mu(B(y,r1)) > 0 for every y in supp nu (open balls), both singular parts vanish. (8) An arbitrary finite plan eta minimises the objective among all finite plans iff its marginals are absolutely continuous with respect to mu, nu and sets as in (2) exist.

Lean: `EVIPaper/Found/E/LETBorelOptimality.lean`, `EVIPaper/Found/E/LETOptimalDensities.lean`, `EVIPaper/Found/E/LETOptimalResidual.lean`, `EVIPaper/Found/E/LETOptimalityCriterion.lean`, `EVIPaper/Found/E/LETOptimalPotentials.lean`, `EVIPaper/Found/E/LETFarSupport.lean`, `EVIPaper/Found/E/LETRectangleVariation.lean`, `EVIPaper/Found/E/LETConullProduct.lean`, `EVIPaper/Found/E/LETOptimizerContact.lean`, `EVIPaper/Found/E/LETDensitySufficiency.lean`, `EVIPaper/Found/E/LETDualUniqueness.lean`, `EVIPaper/Found/R/DualFactorContact.lean`, `exists_borelOptimalDualPair`, `exists_optimal_density_sets`, `exists_logDensity_optimalDualPair`, `isBorelOptimalDualPair_iff_factors_ae_eq_rnDeriv`, `marginal_eq_of_minimizes`, `marginals_equivalent_activeSupport_of_minimizes`, `singularParts_eq_restrict_farSupport_of_minimizes`, `singularParts_eq_zero_of_positive_balls`, `finitePlan_minimizes_iff_density_contact`

Depends on: `E6`, `G0.6`

### `R1.2` — Tight semicontinuous optimal potentials (repaired LMS23 Thm 3.3(1))

Notation: L_tau(d) = -log cos(d)/tau; for g, f: X -> [-inf,inf] the backward transform Tg(x) = sup{g(y) - L_tau(d(x,y)): d(x,y) < pi/2} and the forward transform Sf(y) = inf{f(x) + L_tau(d(x,y)): d(x,y) < pi/2}, both over the open ball of radius pi/2, defined for any real tau. X is a pseudometric space with a measurable structure unless more is said; mu, nu are finite measures; an optimal Borel pair is as in R1.1; a tight optimal pair is an optimal Borel pair (f,g) with f = Tg and g = Sf. Far support of mu = supp mu minus the open pi/2-neighbourhood of supp nu. No nontriviality of mu, nu is assumed anywhere. (1) Existence. X a complete second-countable metric space with its Borel sets, tau > 0: there is a tight optimal pair (f,g) with f = -inf at every point of the far support of mu and g = +inf at every point of the far support of nu. The same holds on a second-countable pseudometric Borel space, tau > 0, when an ordinary plan minimising among ordinary plans is given. (2) Semicontinuity (no hypothesis on tau): for a tight optimal pair, f is lower semicontinuous and g is upper semicontinuous. (3) Domains (tau > 0): for a tight optimal pair, {f > -inf} and {g < +inf} are open; mu({f = +inf}) = 0 and nu({g = -inf}) = 0; supp mu is contained in the closure of {f < +inf} and supp nu in the closure of {g > -inf}; the open pi/2-neighbourhood of supp nu lies in {f > -inf} and that of supp mu in {g < +inf}. (4) Tightening (Borel space, tau > 0): for any optimal Borel pair (f,g), the pair (Tg, S(Tg)) is a tight optimal pair. (5) Contact criterion (second-countable pseudometric Borel space, tau > 0, (f,g) an optimal Borel pair with f lower and g upper semicontinuous, eta any finite plan): eta minimises the objective among all finite plans iff its first marginal is e^{2 tau f} mu, its second marginal is e^{-2 tau g} nu, and supp eta lies in M = {finite contact} ∪ {d(x,y) >= pi/2 and (f(x) = -inf or g(y) = +inf)}, where finite contact means d(x,y) < pi/2, both values real and g(y) - f(x) = L_tau(d(x,y)). Moreover (same space, tau > 0, (f,g) any optimal Borel pair, no semicontinuity needed): every finite plan eta minimising among all finite plans has these two marginals and is concentrated on finite contact, that is, eta-almost every pair is a finite contact (marginals_and_finite_contact; this is the form used by R2.2). M is closed for every pair with f lower semicontinuous, g upper semicontinuous and g(y) <= f(x) + L_tau(d(x,y)) whenever d(x,y) < pi/2 (tau > 0, pseudometric space). (6) Hopf–Lax form (tau = 1 only, arbitrary f, g on a pseudometric space): g = Sf and f = Tg iff the transformed potentials are each other's forward and backward Hopf–Lax transforms at time 1.

Lean: `EVIPaper/Found/E/LETTightOptimality.lean`, `EVIPaper/Found/E/LETTightDomains.lean`, `EVIPaper/Found/E/LETTightFactors.lean`, `EVIPaper/Found/E/LETTightContact.lean`, `EVIPaper/Found/E/LETTightHopfLax.lean`, `EVIPaper/Found/G/LETLogTransforms.lean`, `EVIPaper/Found/G/LETLogContact.lean`, `EVIPaper/Found/R/LETLogTransformFactors.lean`, `IsTightOptimalDualPair`, `IsTightOptimalDualPair.semicontinuous`, `IsTightOptimalDualPair.domains`, `IsBorelOptimalDualPair.tighten`, `exists_tightOptimalDualPair_far_poles_of_minimizes`, `exists_tightOptimalDualPair`, `IsBorelOptimalDualPair.minimizes_iff_marginals_and_support`, `isClosed_logContactSet_of_admissible`, `log_tight_iff_hopfLax_tight`

Depends on: `E6`, `G0.6`, `R1.1`, `R5.1`, `R5.2`

### `R2.1` — Uniqueness of a finite contact point

At a differentiability point x of a locally finite source potential, every finite L_tau-contact is y = x + arctan(tau grad psi0(x)).

Lean: `EVIPaper.finiteLETContactSet_subset_singleton`

### `R2.2` — First-order Monge solution under a regularity hypothesis (LMS23 Cor. 3.5, first-order part, repaired)

Standing hypotheses of every item: E a complete real inner-product space, second-countable, with its Borel sets (no restriction on the dimension); mu, nu finite Borel measures on E; tau > 0; (f,g) an optimal Borel pair for (mu,nu,tau) in the sense of R1.1 (not necessarily tight); D a subset of E such that mu restricted to the active support of mu gives full measure to D; and the regularity hypothesis on D, which is ASSUMED, not proved: for every x in D, f is finite (neither +inf nor -inf) on a neighbourhood of x and its real representative is Frechet differentiable at x. Definitions: T(x) = x + arctan(tau grad f(x)) for x in D (radial arctangent) and T(x) = x off D; q(x) = e^{2 tau f(x)} sqrt(1 + tau^2 |grad f(x)|^2) for x in D and q = 0 off D. An optimal Monge pair for (mu,nu) is a pair (T',q') with T': E -> E, q': E -> [0,inf), both mu-a.e. measurable, T'_#(q'^2 mu) = nu and ∫ [1 + q'^2 - 2 q' cos(min{|x - T'x|, pi/2})] d mu = HK^2(mu,nu). (1) Every finite plan eta minimising the LET objective among all finite plans satisfies y = T(x) for eta-a.e. (x,y). (D need not be measurable; no hypothesis on far target mass.) (2) If D is Borel: a minimising finite plan exists, it equals the image of e^{2 tau f} (mu restricted to the active support) under x -> (x, T(x)), and it is the only minimising finite plan. (3) If D is Borel: q(x)^2 = e^{2 tau f(x)} / e^{-2 tau g(T(x))} for mu-a.e. x, as an identity in [0,+inf]. (4) If D is Borel and nu(far support of nu) = 0: (T,q) is an optimal Monge pair for (mu,nu). (5) If nu(far support of nu) = 0 (D need not be measurable): for every optimal Monge pair (T',q'), q' = q mu-a.e., T' = T mu-a.e. on {q > 0}, and the cone points [T',q'] and [T,q] agree mu-a.e. (6) Pointwise formulas, at x in D with f finite near x and differentiable at x (tau > 0): with xi = (e^{2 tau f} - 1)/(2 tau), T(x) = x + arctan(tau grad xi(x)/(1 + 2 tau xi(x))) and q(x)^2 = (1 + 2 tau xi(x))^2 + tau^2 |grad xi(x)|^2; |x - T(x)| < pi/2 for every x; q(x) cos|x - T(x)| = e^{2 tau f(x)} on D.

Lean: `EVIPaper/Found/E/LETMongeOptimality.lean`, `EVIPaper/Found/G/LETMongeGeometry.lean`, `EVIPaper/Found/E/LETMongeProblem.lean`, `EVIPaper/Found/E/LETMongeCoordinates.lean`, `EVIPaper/Found/E/LETMongeActive.lean`, `EVIPaper/Found/E/LETMongeGraph.lean`, `EVIPaper/Found/E/LETMongeExistence.lean`, `EVIPaper/Found/E/LETMongeUniqueness.lean`, `LogMongeRegularOn`, `IsBorelOptimalDualPair.ae_logMongeTarget_of_minimizes`, `IsBorelOptimalDualPair.existsUnique_minimizing_plan_eq_logMongeGraph`, `IsBorelOptimalDualPair.ae_logMongeGrowth_sq_eq_ratio`, `IsBorelOptimalDualPair.isOptimalMongePair_logMonge`, `IsBorelOptimalDualPair.ae_eq_logMonge_of_optimal`, `IsBorelOptimalDualPair.ae_cone_eq_logMonge_of_optimal`, `logMonge_coordinates_dualSourcePotential`

Depends on: `E11`, `E6`, `R1.1`, `R1.2`, `R2.1`, `R5.1`, `R5.6`

### `R5.1` — Forward generalised Hopf–Lax operator (LMS23 Prop. 4.1, repaired)

xi_t = P_t xi_0 on the physical cone: the two angular-cost formulas, monotonicity and left limit in time, Lipschitz and semiconcavity bounds, semigroup including the critical time, attainment at interior times, concatenation and both directions of the minimising-pair and squared-radius formulas (errata 3.6, 3.20, 3.22, 3.23).

Lean: `EVIPaper/Found/G/HopfLax*.lean`, `EVIPaper/Found/E/ForwardHopfLax.lean`, `EVIPaper/Found/E/HopfLaxSemigroup.lean`, `EVIPaper/Found/E/HopfLaxConcat.lean`, `EVIPaper/Found/E/HopfLaxGeodesic.lean`

Depends on: `G11`

### `R5.2` — Backward Hopf–Lax operator (LMS23 Cor. 4.2, repaired)

bar xi_t = R_{1-t} bar xi_1: bounds, semiconvexity, semigroup, optimality and contact concatenation (errata 3.2, 3.18, 3.24).

Lean: `EVIPaper/Found/G/BackwardHopfLax.lean`, `EVIPaper/Found/G/BackwardHopfLaxBounds.lean`, `EVIPaper/Found/E/BackwardHopfLaxFlow.lean`, `EVIPaper/Found/E/BackwardHopfLaxConcat.lean`, `EVIPaper/Found/E/BackwardHopfLaxOptimality.lean`

Depends on: `R5.1`

### `R5.3` — Contact sets, common gradient and static sets (LMS23 Thm 4.3(1)-(3), repaired)

With u = xi_0 >= -1/2, v = bar xi_1 <= P_1 xi_0 and the contact set Xi_t = {bar xi_t = xi_t}: (1) bar xi_t <= xi_t for every t in [0,1], and Xi_t is closed for 0 < t < 1; (2) at every x in Xi_t, 0 < t < 1, there is a unique g with xi_t(y) - xi_t(x) - (A/2)|y-x|^2 <= <g, y-x> <= bar xi_t(y) - bar xi_t(x) + (B/2)|y-x|^2, where a and bar a are any extended constants with -1/2 <= a <= xi_0(y) and -1/2 <= bar a <= -bar xi_1(y) for every y, A = Lambda_a(t) on the forward side and B = Lambda_{bar a}(1-t) on the backward side (modulus 0 for an infinite constant), and g is the Frechet gradient of both profiles at x; (3) with the same a, bar a: Lip(g_t on Xi_t) <= max{A,B} and |g_t| <= min{A,B}/2; without any choice of constants, Lip(g_t on Xi_t) <= 1/(t(1-t)). The data bounds on a, bar a cannot be dropped (initial value -1/2 at 0 and +inf elsewhere, terminal value 1/2 at pi/2 and -inf elsewhere, t = 1/2: least Lipschitz constant 4); (4) the static sets {xi_0 = -1/2} and {bar xi_1 = 1/2} are closed under the respective semicontinuity, lie in Xi_t for every t in [0,1], equal Xi_t ∩ {xi_t = -1/(2(1-t))} and Xi_t ∩ {bar xi_t = 1/(2t)} for 0 < t < 1 on a proper space, and g_t = 0 on them. The differentiability and gradient statements are for finite-dimensional real inner-product spaces. The uniform constants 1/(t(1-t)) for the Lipschitz bound and 1/(2t(1-t)) for the norm bound are best possible: no smaller constant works for all admissible pairs already on the real line.

Lean: `EVIPaper/Found/G/HopfLaxExtendedRegularity.lean`, `EVIPaper/Found/G/ContactSandwich.lean`, `EVIPaper/Found/G/ContactGradientBounds.lean`, `EVIPaper/Found/E/HopfLaxContactOrder.lean`, `EVIPaper/Found/E/HopfLaxContactGradient.lean`, `EVIPaper/Found/E/HopfLaxStaticContact.lean`, `EVIPaper/Found/E/HopfLaxCutoffProfiles.lean`, `EVIPaper/Found/E/HopfLaxCutoffGradient.lean`, `EVIPaper/Found/E/HopfLaxContactSharpness.lean`, `backwardHopfLax_le_forwardHopfLax`, `isClosed_hopfLaxContactSet`, `hopfLaxContactGradient_spec`, `hopfLaxContactGradient_bounds`, `lipschitzOnWith_hopfLaxContactGradient`

Depends on: `R5.1`, `R5.2`

### `R5.4` — Characteristic maps (T_{s->t}, q_{s->t}) (LMS23 Thm 4.3(4)-(7), repaired)

Standing hypotheses: E a finite-dimensional real inner-product space; u = xi_0: E -> [-1/2,+inf]; v = bar xi_1 with v <= P_1 u; 0 < s < 1; x in Xi_s; tau = t - s; a = xi_s(x), p = g_s(x); factor 1 + 2 tau a. Lower semicontinuity (lsc) of u and upper semicontinuity (usc) of v are assumed exactly where named. (1) Formulas: T_{s->t}(x) = x + arctan(tau p/(1 + 2 tau a)) (bold arctan; the quotient is read as 0 when the factor vanishes, so T = x) and q_{s->t}(x) = sqrt((1 + 2 tau a)^2 + tau^2 |p|^2); 1 + 2 tau a >= min{(1-t)/(1-s), t/s}. (2) Earlier target, 0 <= t < s, factor > 0, u lsc if t = 0: the forward argmin of step s - t from xi_t at x is {T_{s->t}(x)}; T_{s->t}(x) in Xi_t; x lies in the backward optimiser set at y = T_{s->t}(x); |x - y| < pi/2; (1 + 2 tau xi_s(x))(1 - 2 tau xi_t(y)) = cos^2|x - y|; q > 0 and q^2 = (1 + 2 tau xi_s(x))/(1 - 2 tau xi_t(y)). (3) Later target, s < t <= 1, factor > 0, v usc if t = 1: the same with the backward optimiser set at x equal to {T_{s->t}(x)} and x in the forward argmin at y. (4) Static fibres, t in [0,1], u lsc and v usc: the factor vanishes exactly for t = 0 and x in {bar xi_1 = 1/2}, or t = 1 and x in {xi_0 = -1/2}; there T = x and q = 0; on {g_s = 0}, T_{s->t} = x and q = 1 + 2 tau xi_s(x); on the two static sets q = t/s and q = (1-t)/(1-s) (the last with v usc). (5) Time regularity, u lsc and v usc: t -> T_{s->t}(x) and t -> q_{s->t}(x) are analytic within [0,1] and continuous on it; analytic in a neighbourhood of every interior time without semicontinuity. (6) Space regularity: for 0 < t < 1, T_{s->t} is Lipschitz on Xi_s with an explicit constant; for t in {0,1} it is locally Lipschitz on Xi_s minus {bar xi_1 = 1/2}, resp. Xi_s minus {xi_0 = -1/2} (u lsc, v usc); q_{s->t} is 2|t-s|/(s(1-s))-Lipschitz on Xi_s for every t, and q^2 is bounded uniformly in t in [0,1] and x in Xi_s. (7) Bijection: for 0 < s, t < 1, T_{s->t}: Xi_s -> Xi_t is a bijection with inverse T_{t->s}, Lipschitz in both directions; T_{s->t}(Xi_s) is contained in Xi_t for every t in [0,1] (u lsc, v usc). (8) Composition: for 0 < s < 1, 0 < t < 1, r in [0,1], x in Xi_s, u lsc and v usc: T_{t->r}(T_{s->t} x) = T_{s->r} x and q_{t->r}(T_{s->t} x) q_{s->t}(x) = q_{s->r}(x), in every order of the three times; for three interior times no semicontinuity is needed.

Lean: `EVIPaper/Found/G/RadialArctanRegularity.lean`, `EVIPaper/Found/G/HopfLaxContactTarget.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicMaps.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicStatic.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicTime.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicSpatial.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicEarlier.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicReflection.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicLater.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicOrdered.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicComposition.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicFlow.lean`, `EVIPaper/Found/E/HopfLaxCutoffCharacteristic.lean`, `hopfLaxCharTarget`, `hopfLaxCharGrowth`, `hopfLaxCharacteristic_earlier`, `hopfLaxCharacteristic_later`, `hopfLaxCharFactor_zero_iff_static`, `analyticOn_hopfLaxCharacteristic`, `lipschitzOnWith_hopfLaxCharacteristicMap`, `hopfLaxCharacteristicEquiv`, `hopfLaxCharacteristicMap_mapsTo`, `hopfLaxCharacteristic_comp`

Depends on: `R5.1`, `R5.2`, `R5.3`

### `R5.5` — Density points, a.e. differentiability and symmetry of Dg_s (replaces LMS23 Lemma 4.6)

Standing hypotheses: E a finite-dimensional real inner-product space with its Borel structure; mu any additive Haar measure on E (Lebesgue up to a constant); u = xi_0: E -> [-1/2,+inf]; v = bar xi_1 <= P_1 u; 0 < s < 1. No semicontinuity of u or v is assumed. (a) Density points. FullDensityAt mu S x means mu(S ∩ closed ball B_r(x))/mu(closed ball B_r(x)) -> 1 as r -> 0; open balls give the same notion. The density set (tilde Xi_s) is the set of x in Xi_s of full density in Xi_s; it is Borel and mu(Xi_s minus tilde Xi_s) = 0. At every x in tilde Xi_s two derivatives within Xi_s of any map coincide; the tangent cone of Xi_s at x is the whole space. (b) Differentiability domain. D_s is the set of x in tilde Xi_s at which g_s is differentiable within Xi_s; it is Borel and mu(Xi_s minus D_s) = 0 (by Rademacher and (a)). For every globally Lipschitz g that agrees with g_s on Xi_s, D_s = tilde Xi_s ∩ {g differentiable} and Dg(x) = Dg_s(x) on D_s; there is a Borel map J: E -> L(E,E) equal to Dg_s on D_s. (c) Symmetry. Dg_s(x) is symmetric at every x in D_s; more generally any derivative of g_s within Xi_s at a point of tilde Xi_s is symmetric. Also: the relative chain rule (4.54) at a density point.

Lean: `EVIPaper/Found/M/ContactDensity.lean`, `EVIPaper/Found/M/MeasurableFullDensity.lean`, `EVIPaper/Found/M/FullDensityDifferential.lean`, `EVIPaper/Found/G/CyclicLinearSymmetry.lean`, `EVIPaper/Found/G/ContactDifferentialSymmetry.lean`, `EVIPaper/Found/E/HopfLaxContactDifferential.lean`, `EVIPaper/Found/E/HopfLaxContactSymmetry.lean`, `EVIPaper/Found/E/HopfLaxContactMeasurable.lean`, `measure_hopfLaxContactSet_sdiff_densitySet`, `measure_hopfLaxContactSet_sdiff_differentiabilitySet`, `exists_measurable_hopfLaxContactDifferential`, `isSymmetric_hopfLaxContactDifferential`, `CyclicallyMonotoneLinear.isSymmetric`

Depends on: `R5.2`, `R5.3`

### `R5.6` — Jacobian of the characteristic maps (LMS23 Lemma 4.7, without the density-point theorem for bi-Lipschitz maps)

Standing hypotheses: E a finite-dimensional real inner-product space with Borel structure; mu an additive Haar measure; u = xi_0 >= -1/2; v = bar xi_1 <= P_1 u; 0 < s < 1; x in D_s (the full-density relative differentiability domain of g_s, node R5.5); tau = t - s; a = xi_s(x), p = g_s(x), A = Dg_s(x); factor F = 1 + 2 tau a. Semicontinuity of u, v is assumed only in item 5. (1) Formula (4.59a): for every real t with F != 0, T_{s->t} is differentiable at x within Xi_s with derivative I + D arctan((tau/F) p) ∘ ((tau/F) A - (2 tau^2/F^2) p ⊗ p) (bold arctan), and this is the derivative within Xi_s (unique because x is a density point). (2) Time regularity: the derivative and its determinant delta_s(t,x) are C^infinity in t at every t with F != 0, in particular on (0,1); delta_s(s,x) = 1. (3) Expansion: DT_{s->s+h}(x) = I + hA - 2h^2(aA + p ⊗ p) + O(|h|^3) as h -> 0, on both sides. (4) Positivity: for 0 < t < 1, |w| <= L |DT_{s->t}(x) w| with L the Lipschitz constant of the inverse map, so the derivative is invertible and delta_s(t,x) > 0. (5) Endpoints: for t in [0,1] with F != 0, delta_s(t,x) is the limit of delta_s(r,x) as r -> t through (0,1), and is >= 0; with u lsc and v usc, formula (4.59a), smoothness in t and delta >= 0 hold at t = 0 for x not in {bar xi_1 = 1/2} and at t = 1 for x not in {xi_0 = -1/2}. (6) Chain rule: for interior s, t, r, if x in D_s and T_{s->t}(x) in D_t, then DT_{s->r}(x) = DT_{t->r}(T_{s->t} x) DT_{s->t}(x).

Lean: `EVIPaper/Found/G/RadialArctanSmooth.lean`, `EVIPaper/Found/G/SmoothDeterminant.lean`, `EVIPaper/Found/M/FullDensityJacobian.lean`, `EVIPaper/Found/E/HopfLaxJacobianOperator.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicDifferential.lean`, `EVIPaper/Found/E/HopfLaxJacobianExpansion.lean`, `EVIPaper/Found/E/HopfLaxJacobianTime.lean`, `EVIPaper/Found/E/HopfLaxJacobianPositive.lean`, `hasFDerivWithinAt_hopfLaxCharacteristicMap`, `hopfLaxCharacteristicDifferential_eq_jacobianOperator`, `contDiffAt_hopfLaxCharacteristicDifferential`, `isBigO_hopfLaxCharacteristicDifferential_sub_quadratic`, `hopfLaxCharacteristicJacobian_pos`, `hopfLaxCharacteristicJacobian_limit_nonneg`, `hopfLaxCharacteristicDifferential_regular_target`, `hopfLaxCharacteristicDifferential_comp`

Depends on: `R5.3`, `R5.4`, `R5.5`

### `R5.7` — Second derivatives along characteristics and curvature bounds (5.12)/(7.3) (LMS23 Thm 4.8 for q, delta; Prop. 5.7)

Standing hypotheses: E a finite-dimensional real inner-product space of dimension d >= 1 with Borel structure; mu an additive Haar measure; u = xi_0 >= -1/2; v = bar xi_1 <= P_1 u; 0 < s < 1. No semicontinuity is assumed. Notation: gamma(t) = q_{s->t}(x), delta(t) = delta_s(t,x), rho = gamma delta^{1/d}. (1) Common full-measure set: D_s^Q = {x in D_s: T_{s->q}(x) in D_q for all rational q in (0,1)}. It is Borel, equals D_s ∩ the intersection over q of T_{q->s}(D_q), satisfies mu(Xi_s minus D_s^Q) = 0, and is carried into D_q^Q by T_{s->q} for rational q. (2) Radius (4.62b): for every x in Xi_s and 0 < t < 1, with y = T_{s->t}(x): gamma' = 2 xi_t(y) gamma, gamma'' = |g_t(y)|^2 gamma. (3) Determinant (4.62d): for x in D_s, 0 < t < 1 and y = T_{s->t}(x) in D_t, with A = Dg_t(y): delta' = tr A delta, delta'' = ((tr A)^2 - tr A^2 - 4 xi_t(y) tr A - 4|g_t(y)|^2) delta; both quantities at the same base point x. (4) Curvature (5.13), (5.12): under the hypotheses of item 3, gamma''/gamma = |g_t(y)|^2 >= 0 and rho''/rho = ((tr A)^2 - d tr A^2)/d^2 + (1 - 4/d)|g_t(y)|^2 <= (1 - 4/d) gamma''/gamma, with equality for d = 1; and for x in D_s^Q the three relations of (5.12) hold at every real t in (0,1); this gives (7.3) in the form required by the scalar theorem LMS23.P7.1. (5) Convexity of the integrand: for x in D_s^Q, real lambda, real-valued F with LMSCondition d lambda F, and m > 0, the function t -> delta(t) F(m gamma(t)^2/delta(t)) - (lambda/2) m gamma(t)^2 is convex on (0,1).

Lean: `EVIPaper/Found/G/QuadraticJet.lean`, `EVIPaper/Found/G/DeterminantSecondDerivative.lean`, `EVIPaper/Found/G/SymmetricTraceCurvature.lean`, `EVIPaper/Found/E/HopfLaxRationalDifferentiability.lean`, `EVIPaper/Found/E/HopfLaxGrowthAcceleration.lean`, `EVIPaper/Found/E/HopfLaxJacobianAcceleration.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicRho.lean`, `EVIPaper/Found/E/HopfLaxCharacteristicCurvature.lean`, `EVIPaper/Found/E/HopfLaxScalarConvexity.lean`, `measure_hopfLaxContactSet_sdiff_rationalDifferentiabilitySet`, `hasDerivAt_pair_hopfLaxCharacteristicGrowth`, `hasDerivAt_pair_hopfLaxCharacteristicJacobian`, `hopfLaxCharacteristic_curvature`, `hopfLaxCharacteristic_sufficientCurvature`, `convexOn_hopfLaxCharacteristic_densityIntegrand`

Depends on: `LMS23.P7.1`, `R5.4`, `R5.5`, `R5.6`

### `R3.1` — Duality and contact along a given HK geodesic (LMS23 Thm 5.1)

Standing hypotheses: E a complete second-countable real normed space with its Borel sets (no inner product, no restriction on the dimension); gamma: R -> {finite Borel measures on E} a GIVEN constant-speed geodesic for HK on [0,1], i.e. HK(gamma_s, gamma_t) = |t - s| HK(gamma_0, gamma_1) for all s, t in [0,1] (existence of such a curve is not part of the statement); (f,g) a tight optimal pair for (gamma_0, gamma_1) at scale tau = 1 only, in the sense of R1.2. Put u = (e^{2f} - 1)/2 and v = (1 - e^{-2g})/2 (extended values), F_t = forward Hopf–Lax evolution of u at time t, B_t = backward Hopf–Lax evolution of v at time 1 - t. For every t in [0,1] both profiles F_t, B_t are Borel, finite gamma_t-a.e. and their real representatives are gamma_t-integrable; the integrals below are those of the real representatives. (1) For all 0 <= s < t <= 1: ∫ F_t d gamma_t - ∫ F_s d gamma_s = HK^2(gamma_s, gamma_t)/(2(t - s)), and the same identity with B in place of F. (2) For every t in [0,1]: supp gamma_t is contained in the contact set {x: B_t(x) = F_t(x)} (equality of extended values). At t = 0 and t = 1 the contact set is the whole space, by tightness. (3) Admissibility of the profiles (same E; for W = F the hypothesis is u >= -1/2 everywhere, for W = B it is v <= 1/2 everywhere, and both hold for the u, v above; 0 <= s < t <= 1; W = F or W = B): for all x, y with W_s(x) < +inf and W_t(y) > -inf, (1 + 2(t-s) W_s(x)) (1 - 2(t-s) W_t(y)) >= cos^2(min{|x - y|, pi/2}). Together with (1) this is the optimality of the pairs (W_s, W_t) for the dual problem at scale t - s asserted in the source (forwardHopfLax_timeStep_factor_product and backwardHopfLax_timeStep_factor_product).

Lean: `EVIPaper/Found/E/HopfLaxGeodesicDuality.lean`, `EVIPaper/Found/E/HopfLaxGeodesicValues.lean`, `EVIPaper/Found/E/HopfLaxMeasureProfiles.lean`, `EVIPaper/Found/E/HopfLaxGeodesicAdmissibility.lean`, `EVIPaper/Found/E/HopfLaxDualTimeSteps.lean`, `EVIPaper/Found/E/HopfLaxMeasureDuality.lean`, `IsTightOptimalDualPair.geodesic_dual_attainment`, `IsTightOptimalDualPair.support_subset_hopfLaxContactSet`, `IsTightOptimalDualPair.profile_data_at`, `profileIntegral`, `hk_weak_duality_of_le_forwardHopfLax`

Depends on: `E5`, `G0.6`, `R1.1`, `R1.2`, `R5.1`, `R5.2`, `R5.3`

### `R3.2` — Characteristic Monge representation of a given HK geodesic (FIX.t52; repaired LMS23 Thm 5.2)

Standing hypotheses: E a finite-dimensional real inner-product space with its Borel sets; gamma a GIVEN constant-speed HK geodesic on [0,1] of finite Borel measures on E (existence not claimed); (f,g) a tight optimal pair for (gamma_0, gamma_1) at scale 1 (R1.2); u = (e^{2f} - 1)/2, v = (1 - e^{-2g})/2; Xi_s the contact set of the forward profile of u at time s and the backward profile of v at time 1 - s; T_{s->t} and q_{s->t} the characteristic map and growth of R5.4 built from the forward profile and the contact gradient at time s, with q_{s->t} >= 0 (in Lean taken through toNNReal). No absolute continuity or differentiability of the measures is assumed. Throughout 0 < s < 1 (strict) and t in [0,1]; source times s = 0 and s = 1 are not covered. (1) (T_{s->t}, q_{s->t}) is a unique Monge solution from gamma_s to gamma_t, meaning: (a) it is an optimal Monge pair: both maps are gamma_s-a.e. measurable, (T_{s->t})_#(q_{s->t}^2 gamma_s) = gamma_t, and ∫ [1 + q^2 - 2 q cos(min{|x - T x|, pi/2})] d gamma_s = HK^2(gamma_s, gamma_t); (b) cone uniqueness: every optimal Monge pair (S,p) from gamma_s to gamma_t has [S,p] = [T,q] as points of the cone, gamma_s-a.e.; (c) there is a finite plan eta minimising the LET objective for (gamma_s, gamma_t) among all finite plans, eta is the image of its first marginal under x -> (x, T_{s->t}(x)), and every minimising finite plan equals eta. (2) (T_{s->t})_#(q_{s->t}^2 gamma_s) = gamma_t, and HK^2(gamma_s, gamma_t) equals the integral over the contact set Xi_s of 1 + q^2 - 2 q cos(min{|x - T x|, pi/2}) against gamma_s. (3) The pair equal to (T_{s->t}, q_{s->t}) on Xi_s and to (identity, 0) off Xi_s is Borel measurable and is again a unique Monge solution in the sense of (1).

Lean: `EVIPaper/Found/E/HopfLaxGeodesicMonge.lean`, `EVIPaper/Found/E/HopfLaxMongeSolution.lean`, `EVIPaper/Found/E/HopfLaxMongeBorel.lean`, `EVIPaper/Found/E/HopfLaxMongeDiagonal.lean`, `EVIPaper/Found/E/HopfLaxMongeDual.lean`, `EVIPaper/Found/E/HopfLaxMongeRegular.lean`, `EVIPaper/Found/E/HopfLaxMongeSubinterval.lean`, `EVIPaper/Found/E/HopfLaxMongeTime.lean`, `EVIPaper/Found/R/HopfLaxMongeLog.lean`, `IsUniqueMongeSolution`, `IsTightOptimalDualPair.characteristic_monge`, `IsTightOptimalDualPair.characteristic_monge_later`, `IsTightOptimalDualPair.characteristic_weightedImage_and_cost`, `IsTightOptimalDualPair.characteristic_monge_on_contact`

Depends on: `E6`, `R1.1`, `R1.2`, `R2.2`, `R3.1`, `R5.1`, `R5.2`, `R5.3`, `R5.4`, `R5.6`

### `R3.3` — Restriction of geodesics along characteristics (geodesic assertion of LMS23 Thm 5.4, repaired)

Definition: for 0 < s < 1, u >= -1/2 everywhere and a finite Borel measure nu on E, nu_t := (T_{s->t})_#(q_{s->t}^2 nu) for every real t, with T_{s->t}, q_{s->t} the characteristic map and growth of R5.4 built from the forward profile xi_s of u and the contact gradient g_s; nu_s = nu. (1) General theorem. Hypotheses: E a finite-dimensional real inner-product space with its Borel sets; 0 < s < 1; u: E -> [-inf,inf] lower semicontinuous with u >= -1/2 everywhere; v upper semicontinuous with v <= P_1 u (forward Hopf–Lax evolution of u at time 1); nu a finite Borel measure with nu-a.e. point in the contact set Xi_s of u, v at time s. No geodesic and no optimal pair is assumed. Conclusion: t -> nu_t is a constant-speed HK geodesic on [0,1], i.e. HK(nu_a, nu_b) = |b - a| HK(nu_0, nu_1) for a, b in [0,1], and HK^2(nu_0, nu_1) = ∫ (4 xi_s^2 + |g_s|^2) d nu. (2) Corollary. For gamma a given constant-speed HK geodesic, (f,g) a tight optimal pair for (gamma_0, gamma_1) at scale 1, 0 < s < 1, and nu a finite Borel measure with supp nu contained in supp gamma_s: t -> nu_t, built from u = (e^{2f} - 1)/2, is a constant-speed HK geodesic on [0,1]. (3) Corollary. The same for nu = gamma_s restricted to an arbitrary set P (no measurability of P in the Lean statement). Supporting statements: the upper bound HK^2(nu_a, nu_b) <= (b - a)^2 ∫ (4 xi_s^2 + |g_s|^2) d nu for all a, b in [0,1], endpoints included; the lower bound for 0 < a < b < 1 only; and, in any pseudometric space, an upper bound on the closed square together with a lower bound on increasing interior pairs gives a constant-speed geodesic with dist^2(gamma_0, gamma_1) = c.

Lean: `EVIPaper/Found/E/HopfLaxRestrictionGeodesic.lean`, `EVIPaper/Found/E/HopfLaxRestrictionMeasure.lean`, `EVIPaper/Found/E/HopfLaxRestrictionCost.lean`, `EVIPaper/Found/E/HopfLaxRestrictionDual.lean`, `EVIPaper/Found/G/GeodesicEnergyExtension.lean`, `hopfLaxRestriction_isGeodesic`, `IsTightOptimalDualPair.characteristic_isGeodesic_of_support`, `IsTightOptimalDualPair.characteristic_isGeodesic_restrict`, `hopfLaxRestrictionMeasure`, `hkDistance_sq_hopfLaxRestriction_le`, `hopfLaxRestriction_dual_lower`, `isGeodesic_of_dist_sq_bounds`

Depends on: `E11`, `E5`, `G0.6`, `R1.2`, `R3.1`, `R3.2`, `R5.1`, `R5.3`, `R5.4`

### `R3.4` — Densities along a given HK geodesic: propagation, interior formula, static law, endpoint fibre sum (LMS23 Cor. 5.5(1)-(2), repaired (3))

Setting throughout: E a finite-dimensional real inner-product space with its Borel sets; m any additive Haar measure on E; gamma a GIVEN constant-speed HK geodesic on [0,1] of finite Borel measures (existence not claimed); (f,g) a tight optimal pair for (gamma_0, gamma_1) at scale 1 (except in 1(b)); u = (e^{2f} - 1)/2, v = (1 - e^{-2g})/2; Xi_s the contact set at time s; T = T_{s->t}, q = q_{s->t} the characteristic map and growth, J = J_{s->t} the Jacobian determinant of T within the contact set. Transported density of a function c: w = c q^2 / J, in [0,+inf]. (1) Propagation of absolute continuity. (a) For 0 < s < 1 and 0 < t < 1: gamma_s << m implies gamma_t << m. (b) For 0 < t < 1, with no dual pair supposed: gamma_0 << m and (gamma_1 restricted to the far support of gamma_1 relative to gamma_0) << m imply gamma_t << m; far support = supp gamma_1 minus the open pi/2-neighbourhood of supp gamma_0. (2) Interior formula, fixed pair of times, almost everywhere. For 0 < s < 1 and 0 < t < 1 (s = t allowed) and Borel c_s, c_t with m.withDensity c_s = gamma_s and m.withDensity c_t = gamma_t: c_t(T x) = c_s(x) q(x)^2 / J(x) for m-a.e. x in Xi_s, as an identity in [0,+inf]. The exceptional null set depends on (s,t) and on the representatives. (3) Static law. (i) Simultaneous in t on the static sets: for u >= -1/2 lower semicontinuous, v upper semicontinuous, v <= P_1 u, 0 < s < 1 and any function c: for m-a.e. x in the creation set {v = 1/2}, for all t in (0,1) at once, c(x) q^2/J = (t/s)^2 c(x); and for m-a.e. x in the annihilation set {u = -1/2}, for all t in (0,1) at once, c(x) q^2/J = ((1-t)/(1-s))^2 c(x). (ii) As a measure identity, for the geodesic and 0 < s, t < 1, with no absolute continuity assumed: gamma_t restricted to {v = 1/2} equals (t/s)^2 times gamma_s restricted to it, and gamma_t restricted to {u = -1/2} equals ((1-t)/(1-s))^2 times gamma_s restricted to it. (4) Endpoint fibre sum with domination. For 0 < s < 1, t in [0,1] (so t = 0, t = 1 and interior t), Borel densities c_s, c_t of gamma_s, gamma_t with respect to m: let G = (common rational-time differentiability set D_s^Q) ∩ {c_s > 0}, S = {x in G: characteristic factor != 0 and J(x) > 0}, w = c_s q^2/J. Then m({x in G: factor != 0, J(x) = 0}) = 0; every fibre S ∩ T^{-1}{y} is countable; c_t(y) = sum of w(x) over x in S ∩ T^{-1}{y} for m-a.e. y; and w(x) <= c_t(T x) for m-a.e. x in S.

Lean: `EVIPaper/Found/E/HopfLaxDensityPropagation.lean`, `EVIPaper/Found/E/HopfLaxCreationResidual.lean`, `EVIPaper/Found/E/HopfLaxInteriorDensityGeometry.lean`, `EVIPaper/Found/E/HopfLaxInteriorDensity.lean`, `EVIPaper/Found/E/HopfLaxStaticDensity.lean`, `EVIPaper/Found/E/HopfLaxStaticDensityLaw.lean`, `EVIPaper/Found/E/HopfLaxCriticalDensity.lean`, `EVIPaper/Found/E/HopfLaxEndpointDensityGeometry.lean`, `EVIPaper/Found/E/HopfLaxEndpointDensity.lean`, `EVIPaper/Found/E/HopfLaxTransportedDensityLimit.lean`, `EVIPaper/Found/E/HopfLaxGeodesicEndpointDensity.lean`, `EVIPaper/Found/M/AreaDensity.lean`, `EVIPaper/Found/M/BorelBiLipschitzPartition.lean`, `EVIPaper/Found/M/DensityTransportNull.lean`, `EVIPaper/Found/M/InjectiveDensityTransport.lean`, `EVIPaper/Found/M/NonsingularArea.lean`, `IsTightOptimalDualPair.absolutelyContinuous_of_interior`, `absolutelyContinuous_of_initial_farTarget`, `IsTightOptimalDualPair.characteristic_density_ae`, `ae_hopfLaxTransportedDensity_static`, `IsTightOptimalDualPair.static_restrict_measure`, `IsTightOptimalDualPair.static_rnDeriv_ae`, `measure_hopfLaxCriticalDensitySet_eq_zero`, `IsTightOptimalDualPair.characteristic_endpoint_density_sum`, `IsTightOptimalDualPair.characteristic_endpoint_rnDeriv_sum`, `EVIPaper.weighted_nonsingular_area`

Depends on: `E11`, `E6`, `R1.1`, `R1.2`, `R2.2`, `R3.2`, `R5.1`, `R5.3`, `R5.4`, `R5.5`, `R5.6`, `R5.7`

### `R3.5` — Lebesgue decomposition along a given HK geodesic (LMS23 Cor. 5.6, repaired)

Hypotheses: E a finite-dimensional real inner-product space with its Borel sets; m an additive Haar measure on E; gamma a GIVEN constant-speed HK geodesic on [0,1] of finite Borel measures (existence not claimed); (f,g) a tight optimal pair for (gamma_0, gamma_1) at scale 1; 0 < s < 1. Let gamma_s = mu^a + mu^sing be the Lebesgue decomposition of gamma_s with respect to m (mu^a = m.withDensity of the Radon–Nikodym derivative, mu^sing the singular part), and let a_t = (T_{s->t})_#(q_{s->t}^2 mu^a) and b_t = (T_{s->t})_#(q_{s->t}^2 mu^sing) be their weighted images along the characteristics (the curves of R3.3 started from mu^a and mu^sing). Then: (i) both t -> a_t and t -> b_t are constant-speed HK geodesics on the closed interval [0,1]; (ii) for every t in [0,1]: gamma_t = a_t + b_t as measures, and b_t is singular with respect to m; (iii) for every t in the open interval (0,1) only: a_t << m, a_t is the absolutely continuous part of gamma_t and b_t is the singular part of gamma_t with respect to m. Nothing is asserted about absolute continuity of a_0 or a_1. Second form: for a given geodesic, m and 0 < s < 1 alone (no dual pair supposed), there exist curves a, b with (i), (ii), (iii); in this form a, b are not tied to the characteristic formula.

Lean: `EVIPaper/Found/E/HopfLaxGeodesicSplitting.lean`, `EVIPaper/Found/M/HKLebesgueParts.lean`, `EVIPaper/Found/E/HopfLaxAbsoluteTransport.lean`, `EVIPaper/Found/E/HopfLaxSingularTransport.lean`, `IsTightOptimalDualPair.characteristic_lebesgue_splitting`, `exists_geodesic_lebesgue_splitting`, `mutuallySingular_hopfLaxTransportGrowth`, `hopfLaxCharacteristic_transport_absolutelyContinuous`, `HKMeasure.eq_lebesgueParts_of_add`, `transportGrowthMeasure_add`

Depends on: `E11`, `G0.6`, `R1.2`, `R2.2`, `R3.2`, `R3.3`, `R3.4`, `R5.1`, `R5.3`, `R5.4`, `R5.7`, `X3`

## Angle condition and semiconcavity (LaM19 §4, LaM22 §6)

### `R8` — Deterministic cone lift of every Euclidean HK geodesic

For every HK geodesic on R^d and s in (0,1) there are explicit cone paths over a full-measure label set that represent the geodesic at all times, with optimal pair plans for all pairs of times. If both endpoint measures are supported in a closed convex set, all these paths lie in the cone over that set on one common full-measure set.

Lean: `exists_confined_characteristic_lift`, `LogEntropyTransport.IsTightOptimalDualPair.characteristicPlan_optimal`, `LogEntropyTransport.IsTightOptimalDualPair.ae_characteristicConePoint_isGeodesic`, `LogEntropyTransport.IsTightOptimalDualPair.ae_characteristic_endpoints_of_zero_residual`

Depends on: `R3.2`

### `FIX.cone-interpolation` — Interpolation in the cone over a convex Euclidean domain at all angles

On the physical cone over a convex Euclidean domain there is a jointly Borel constant-speed interpolation for every pair of endpoints: the polar chord at angles below pi, the path through the apex at angles at least pi; the square of the radius has second derivative 2 d_C^2.

Lean: `PhysicalCone.isGeodesicBetween_allAngleInterp`, `PhysicalCone.measurable_allAngleInterp`, `PhysicalCone.has_second_deriv_radius_sq`, `PhysicalCone.has_second_derivWithin_radius_sq`

### `G7` — Explicit semiconcavity of the Euclidean cone distance

In the cone over a real inner-product space: along every constant-speed geodesic with endpoint radii at least m > 0, for an observer of radius at most M (possibly the apex), the three base points in a closed ball of radius D < pi/2, half the squared distance is K-semiconcave with K = 1 + 2M/(m cos D).

Lean: `PhysicalCone.concaveOn_half_dist_sq_geodesic`, `PhysicalCone.dist_sq_interpolation_bound`, `PhysicalCone.deriv2_dist_sq_geodesic_le`

### `G8` — Local angle condition in the Euclidean cone

On the physical cone over a real inner-product space, at a point z of positive radius R: every cone geodesic from z has one-sided radial and base derivatives (p, u) whose norm sqrt(p^2 + R^2 |u|^2) is its speed; for two such geodesics the two-time comparison product converges, as both times tend to 0 independently, to p q + R^2 <u, v>; hence the positive-weight Gram condition holds at z for every finite family of geodesics.

Lean: `PhysicalCone.cosine_polarization_sinc`, `PhysicalCone.tendsto_Theta_of_right_coordinate_derivatives`, `PhysicalCone.exists_geodesic_right_tangent`, `PhysicalCone.tangent_norm_eq_speed`, `PhysicalCone.gramLAC_of_radius_pos`

### `G9` — Gram 3-LAC implies the angle-sum LAC of Section 5

Positive-weight Gram 3-LAC implies the three-angle-sum condition used in Lean Sec5, including angles equal to pi.

Lean: `Sec5.GramLAC.lac`, `GramAngleScalar.sum_le_two_pi_of_positive_gram`

### `G10` — Angle conventions agree

For two nonconstant geodesics from the same point, their Section 5 upper angle equals both the limsup of their Euclidean comparison angles and the arccosine of the least cluster value of their comparison cosines as the two positive times tend independently to zero (the common initial point is necessary).

Lean: `Sec5.liminf_comparisonCosine_eq`, `Sec5.upAngle_eq_arccos_sInf_comparisonCosineAccumulation`, `Sec5.limsup_comparisonAngle_eq`, `Sec5.liminf_comparisonCosine_reparam`

### `C1` — HK satisfies the local angle condition on closed Euclidean domains

Every finite measure on a measurable complete (in particular closed) subset of a finite-dimensional real inner-product space satisfies, in HK, the positive-weight Gram condition for every finite family of nonconstant geodesics from it: the sum of b_i b_j cos(upper angle of gamma_i, gamma_j) is nonnegative for all b_i > 0; hence the three-angle condition LAC. Convexity of the subset is not assumed.

Lean: `Sec5.gramLAC_hk`, `Sec5.gramLAC_hk_subdomain`, `Sec5.lac_hk_subdomain`, `LogEntropyTransport.exists_complete_characteristic_lifts`

Depends on: `E5`, `G10`, `G8`, `G9`, `M2`, `R8`

### `C2` — Uniform density, short transport and ball-mass bounds along geodesics

X a compact subset of a finite-dimensional Euclidean space, m a finite Borel measure of full support, 0 < delta <= 1. There are r < pi/2, c > 0 and M such that every measure in the HK geodesic cover of the class of densities in [delta, 1/delta] has mass at most M and gives mass at least c to every ball of radius r. For two measures with these bounds, every ordinary optimal plan has marginal densities in [C, 1/C] and transports over distance at most arccos C, C = cos^2(r) c / M; in particular no singular remainders.

Lean: `Sec5.exists_ballMassBoundsOn_geodCover_symmetricDensityClass`, `LogEntropyTransport.optimalDensityBounds_of_ballMass`

Depends on: `R1.1`, `R8`

### `C3` — Semiconcavity of HK^2/2 on density-bounded sets

X a compact subset of a finite-dimensional Euclidean space, m a finite Borel measure of full support, 0 < delta <= 1. There is K >= 0 such that for every HK geodesic whose endpoints have densities in [delta, 1/delta] with respect to m and every w in the HK geodesic cover of that class, t -> HK^2(mu_t, w)/2 - K HK^2(mu_0, mu_1) t^2/2 is concave on [0,1].

Lean: `Sec5.cp_semiconc_hk_observers`, `Sec5.cp_semiconc_hk_recovery_observers`

Depends on: `C2`, `G7`, `R8`

### `C4` — Semiconcavity transfers to SHK

X a compact subset of a finite-dimensional Euclidean space, m a finite Borel measure of full support, 0 < delta <= 1. There is K >= 0 such that for every SHK geodesic whose endpoints are probabilities with densities in [delta, 1/delta] and every w in the SHK geodesic cover of that class, t -> SHK^2(sigma_t, w)/2 - K SHK^2(sigma_0, sigma_1) t^2/2 is concave on [0,1]; K = (pi/2)((1+2k)/sqrt 2 + 2k) + 1 with k the HK constant for delta/2. Abstractly: on a metric cone, semiconcavity along unit-radius chord lifts transfers to the base for geodesics and observers within distance D < pi.

Lean: `Sec5.cp_semiconc_shk_observers`, `Sec5.cp_semiconc_shk_recovery_observers`, `UnitChord.concaveOn_half_sq_of_cone`, `UnitChord.observerBound_pi_div_two`

Depends on: `C3`, `S2`

### `C5` — Angle condition transfers to SHK

Gram LAC of the cone at radius one implies Gram LAC of the base; hence SHK satisfies LAC.

Lean: `SphereAngle.gramLAC_base_of_cone`, `Sec5.gramLAC_shk_of_hk`, `Sec5.gramLAC_shk_subdomain`, `Sec5.lac_shk_subdomain`

Depends on: `C1`, `S2`

## Manuscript §5: compact domains

### `cp:semiconc` — Semiconcavity with observers in the geodesic cover (Proposition 5.18)

For 0 < delta < 1 there is kappa(X,delta) such that HK^2/2 (resp. SHK^2/2) is kappa-semiconcave along geodesics between delta-density-bounded measures, and LAC holds: the geometric hypothesis (G_kappa).

Lean: `Sec5.cp_semiconc_hk`, `Sec5.cp_semiconc_shk`, `Sec5.cp_semiconc_hk_indexed`, `Sec5.cp_semiconc_shk_indexed`

Depends on: `C1`, `C3`, `C4`, `C5`, `G10`, `G9`

### `cp:nouphill` — No transport towards higher density (Lemma 5.4)

Lean statement (complete second-countable metric space X, finite reference measure m; E convex on [0,inf), continuous at 0, E(0) = 0; the relaxed energy with its singular term; tau > 0). Let mu0 << m be a nonzero finite measure [a probability] and mu1 a minimiser of the HK [SHK] step functional from mu0. (1) mu1 << m. (2) For every admissible cone plan with marginals mu0, mu1 whose cost with the cosine cut off at pi/2 equals HK^2(mu0,mu1), and every function rho1 equal m-a.e. to the density of mu1: rho1(x1) <= rho1(x0) for almost every pair of the plan with both radii positive. (3) For every pair (T,q) with T_#(q^2 mu0) = mu1 and cost equal to HK^2 (the pair of (2.13), supplied, not constructed) and every such rho1: rho1(T x) <= rho1(x) for mu0-a.e. x with q(x) > 0. The printed lemma supposes rho0 > 0 a.e. on a compact convex X; Lean uses only mu0 nonzero.

Lean: `Sec5.cp_nouphill_ac_hk`, `Sec5.cp_nouphill_ac_shk`, `Sec5.cp_nouphill_plan_hk`, `Sec5.cp_nouphill_plan_shk`, `Sec5.cp_nouphill_hk`, `Sec5.cp_nouphill_shk`

Depends on: `E11`, `E16`, `E5`, `E6`, `E9`, `G0.6`, `R2.2`, `R5.1`, `R6`, `S1`, `X3`, `prelim:energy`, `prelim:split`

### `cp:density-hk` — One-step density bounds for HK (Proposition 5.5)

Lean statement (complete second-countable metric space X, finite reference measure m; E convex on [0,inf), continuous at 0, E(0) = 0; the relaxed energy; tau > 0; densities with respect to m; mu1 any supplied minimiser of the HK step functional from mu0 << m). (i) If mu0 is nonzero and rho0 >= c > 0 a.e., then for b > 0 and a supporting slope e of E at b: rho1 >= min{b, c/(1+2 tau max(e,0))^2} a.e.; if also m(X) > 0 then mu1 is nonzero. (ii) If mu0 is nonzero and rho0 <= c, then for a > 0 and a supporting slope e at a with 1+2 tau e > 0: rho1 <= max{a, c/(1+2 tau min(e,0))^2} a.e. (iii) If m(X) > 0, 0 < l <= rho0 <= u, L = max(e_l,0), U = max(-e_u,0) for supporting slopes at l and u, and 2 tau U < 1, then along any N supplied successive minimisers, for n <= N (n = 0 included): mu_n << m, l/(1+2 tau L)^(2n) <= rho_n <= u/(1-2 tau U)^(2n), and for tau U <= 1/4 also l exp(-4 L n tau) <= rho_n <= u exp(8 U n tau). The printed proposition has Lebesgue measure on a compact convex X and rho0 > 0 a.e.

Lean: `Sec5.cp_density_hk_lower`, `Sec5.cp_density_hk_ne_zero`, `Sec5.cp_density_hk_upper`, `Sec5.cp_density_hk_iter`

Depends on: `E4`, `E5`, `E6`, `E9`, `X3`, `cp:nouphill`, `prelim:energy`

### `cp:density-shk` — One-step density bounds for SHK (Proposition 5.7)

Lean statement (complete second-countable metric space X, finite reference measure m; E convex on [0,inf), continuous at 0, E(0) = 0; the relaxed energy; tau > 0). Let mu0 << m be a probability whose density with respect to m lies in [l,u] a.e., 0 < l <= u, and mu1 a supplied minimiser of the SHK step functional over the probabilities. Then mu1 << m and its density lies in [l,u] a.e. Iterated form: along any finite run of supplied successive minimisers, with positive step sizes that may vary, every member (the initial one included) is absolutely continuous with density in [l,u]. The printed proposition has Lebesgue measure on a compact convex X and one step size.

Lean: `Sec5.cp_density_shk`, `Sec5.cp_density_shk_iter`

Depends on: `E4`, `E5`, `E6`, `X3`, `cp:density-hk`, `cp:nouphill`, `prelim:energy`

### `cp:deriv` — Derivative of the squared distance (Lemma 5.9)

Under kappa-semiconcavity and LAC, the derivative of the squared distance to an observer along a geodesic is controlled by that along a second geodesic. Statement due to Savaré and Muratori–Savaré, quoted without proof.

Lean: `cp_deriv0`, `cp_deriv`, `cp_deriv0_secant`, `cp_deriv_secant`, `GeomHyp.deriv`

### `cp:euler` — Discrete Euler inequalities (Lemma 5.10)

For an exact step: directional inequality, slope bound |d phi|(x_{n+1}) <= d(x_n,x_{n+1})/tau and energy inequality. Statement due to Savaré and Muratori–Savaré, quoted without proof.

Lean: `cp_euler_dir`, `cp_euler_slope`, `cp_euler_energy`, `cp_euler_slope_step`, `Standing.cp_euler_d2`, `Standing.cp_euler_d3`, `Standing.cp_eq_incr_slope`, `Standing.cp_eq_incr_dist`

### `cp:error` — Corrected error estimate (Lemma 5.11)

The accumulated error of the scheme over [0,T] is bounded by a telescoping sum of order tau (corrects LaM22 Lemma 5.17).

Lean: `Standing.cp_eq_telescope`, `Standing.cp_error`

Depends on: `cp:euler`

### `cp:approxEVI` — Approximate EVI for the interpolant (Proposition 5.12)

Standing assumptions of Section 5.4, T > 0, N = ceil(T/tau), A a set on which (G_kappa) holds and which contains x_0..x_N. Manuscript: for every admissible geodesic interpolant, every observer v in A^g and a.e. t in (0,T), the derivative of d^2(u(t),v)/2 satisfies the EVI up to the error Er(t). Lean: the same inequality for the upper right Dini derivative at every t in [0,T), for observers v in A^g of finite energy, with A satisfying the derivative-only hypothesis DerivGeomHyp.

Lean: `Standing.cp_approxEVI`

Depends on: `cp:deriv`, `cp:euler`

### `cp:abstract` — Abstract generation theorem (Theorem 5.14)

Complete geodesic metric space, phi proper, lsc, weakly geodesically lambda-convex; nested sets A_1 in A_2 in ... in dom |d phi| and constants kappa_j >= 0 with (A1) the geometric hypothesis (G_{kappa_j}) on A_j, (A2) for data in the union the schemes stay in some A_j up to time T for small steps, (A3) the union is dense in energy (see cp:abstract for the exact form). Then there is a unique EVI_lambda flow on the closure of dom phi, the limit of the schemes from regular data.

Lean: `cp_abstract'`

Depends on: `MuS20.EVI`, `cp:approxEVI`, `cp:error`, `cp:euler`

### `cp:strong` — Strong convexity a posteriori (Corollary 5.17)

Under the assumptions of the abstract theorem phi is lambda-convex along every geodesic joining points of its domain inside the closure of the domain.

Lean: `cp_strong'`, `cp_strong_of_abstract'`

Depends on: `cp:abstract`, `prelim:MS-convex`

### `cp:exist` — Existence of minimisers on compact X (Lemma 5.19)

Lean statement (compact metric space X, complete and second countable, with a finite reference measure; E convex on [0,inf), continuous at 0, E(0) = 0; the relaxed energy with its singular term). (SHK) For every tau > 0 and every probability y there is a minimiser of nu -> E(nu) + SHK^2(y,nu)/(2 tau) over all probabilities, and every minimiser has finite energy if E(y) < inf. (HK) Let a, b >= 0 with E(c) >= -a c - b for c >= 0, tau > 0 and 2 a tau < 1. For every finite measure y there is a minimiser of the HK step functional over all finite measures, and every minimiser has finite energy if E(y) < inf. (Uniform form) There is tau_e > 0 such that an HK minimiser exists for all 0 < tau <= tau_e and all y. The printed lemma is the case X compact convex in R^d with Lebesgue measure.

Lean: `Sec5.cp_exist_hk`, `Sec5.cp_exist_shk`, `Sec5.cp_exist_hk_uniform`, `Sec5.cp_exist_hk_bounded_sublevels`, `Sec5.affine_le_relaxedEnergy_finite`

Depends on: `E5`, `E7`, `R6`, `S3.top`, `X3`, `prelim:energy`, `prelim:lsc`

### `cp:recovery` — Recovery by regular measures (Lemma 5.20)

Lean statement (compact metric space X, finite reference measure m with full support, that is m(U) > 0 for every nonempty open U; E convex on [0,inf), continuous at 0, E(0) = 0; the relaxed energy). For every finite measure mu [every probability], of finite energy or not, there are z_j, each absolutely continuous with density in [delta_j, 1/delta_j] for some delta_j in (0,1) and with finite descending slope in HK [in SHK], such that z_j -> mu in HK [SHK] and E(z_j) -> E(mu) in the extended reals. If a probability mu has density at most M, the densities of the z_j are at most M. Consequently these regular measures are dense in both spaces and the closure of the domain of the energy is the whole space. The printed lemma has Lebesgue measure on a compact convex X and supposes finite energy.

Lean: `Sec5.cp_recovery_hk`, `Sec5.cp_recovery_shk`, `Sec5.cp_recovery_shk_density_cap`, `Sec5.cp_recovery_hk_dense`, `Sec5.cp_recovery_shk_dense`, `Sec5.cp_recovery_hk_domain_closure`, `Sec5.cp_recovery_shk_domain_closure`, `Sec5.cp_recovery_hk_from_bounded_densities`, `Sec5.cp_recovery_shk_from_bounded_densities`

Depends on: `E7`, `S3.top`, `X3`, `cp:density-hk`, `cp:density-shk`, `cp:euler`, `cp:exist`, `cp:nouphill`, `prelim:energy`, `prelim:lsc`

### `cp:invariance` — Invariant sets (Lemma 5.21)

If E is weakly geodesically lambda-convex, the sets of delta_j-density-bounded measures of finite slope satisfy (A1)-(A3) of the abstract theorem.

Lean: `MeasureInterface.cp_invariance`, `Sec5.cp_invariance_hk`, `Sec5.cp_invariance_shk`, `Sec5.cp_invariance_hk_regular_horizon`, `Sec5.cp_invariance_shk_regular_horizon`, `Sec5.cp_semiconc_hk_indexed`, `Sec5.cp_semiconc_shk_indexed`, `Sec5.cp_invariance_hk_abstract, Sec5.cp_invariance_shk_abstract`

Depends on: `cp:density-hk`, `cp:density-shk`, `cp:euler`, `cp:exist`, `cp:recovery`, `cp:semiconc`

### `cp:main` — Flows and minimizing movements on compact domains (Theorem 5.22)

X in R^d compact convex with nonempty interior, E finite, convex, lsc, E(0)=0, relaxed energy weakly geodesically lambda-convex on (M(X),HK) [resp. (P(X),SHK)]. (i) A unique EVI_lambda flow on the closure of dom E, which is the whole space, with the properties of Proposition 2.15. (ii) For mu0 in dom E and all small tau (all tau > 0 for SHK) exact schemes exist, and the piecewise constant and all geodesic interpolants converge locally uniformly to the flow, with the error bound (2.30).

Lean: `Sec5.cp_main_hk_finite_energy`, `Sec5.cp_main_shk_finite_energy`, `Sec5.cp_main_hk_flow`, `Sec5.cp_main_shk_flow`, `Sec5.cp_scheme_shk`, `Sec5.cp_scheme_hk`, `MeasureInterface.cp_main'`

Depends on: `E7`, `E8`, `FIX.mm-finite-energy`, `MuS20.EVI`, `S3.geo`, `S3.top`, `X3`, `cp:abstract`, `cp:euler`, `cp:exist`, `cp:invariance`, `cp:recovery`, `prelim:MS-error`, `prelim:energy`, `prelim:envelope`

### `cp:weakstrong` — Weak and strong convexity coincide (Corollary 5.23)

X, E, lambda as in Theorem 5.24 (X compact convex with nonempty interior, E finite convex lsc, E(0)=0). If the relaxed energy is weakly geodesically lambda-convex on (M(X),HK) [on (P(X),SHK)], then it is strongly geodesically lambda-convex there.

Lean: `MeasureInterface.cp_weakstrong'`, `Sec5.cp_weakstrong_hk, Sec5.cp_weakstrong_shk`

Depends on: `cp:main`, `cp:recovery`, `cp:strong`

### `LaM22.T6.6` — The compact theorem of the earlier paper under its own hypotheses

As printed (Laschos–Mielke, Theorem 6.6): X in R^d compact, convex, with nonempty interior; Assumption A: E: [0,inf) -> R convex and the energy geodesically lambda-convex for some real lambda, on (M(X),HK) resp. (P(X),SHK). Then for all mu0 = rho0 L with 0 < rho_min <= rho0 <= rho_max < inf a.e. in X, the geodesically interpolated solutions of the minimizing-movement schemes of (M(X),E,HK) resp. (P(X),E,SHK) converge to a complete solution of EVI_lambda; moreover for every mu0 in the HK-closure of dom E in M(X) (resp. SHK-closure in P(X)) there exists a unique EVI solution emanating from mu0.

Lean: `LaM22OriginalCompact.originalHK`, `LaM22OriginalCompact.originalSHK`, `LaM22OriginalCompact.continuousWithinAt_zero`, `LaM22OriginalCompact.Theorem66Flow`

Depends on: `C4`, `FIX.dini-to-integral`, `FIX.lam22-endpoint`, `FIX.mm-finite-energy`, `cp:invariance`, `cp:main`, `cp:recovery`

### `cp:negpowers-decay` — Convergence of the negative-power flows (Corollary 5.25)

X compact convex with nonempty interior, (d,q) in the admissible range, S_t the EVI_0 flow of E_q on (P(X), SHK). The normalised Lebesgue measure is the unique minimiser, with energy -M, M = |X|^{1-q}. (i) energy gap <= pi^2/(8t) for t > 0. (ii) For 0 < c < M, T_c = pi^2/(8(M-c)), lambda_c = 2qc: SHK(S_t nu, minimiser) <= (pi/2) exp(-lambda_c (t-T_c)) for t >= T_c, and energy gap <= lambda_c pi^2 / (8 (exp(lambda_c (t-T_c)) - 1)) for t > T_c. Every initial probability; no lower bound on the diameter.

Lean: `Sec5.cp_negpowers_decay`, `Sec5.zeroEVI_energy_gap`, `Sec5.sublevel_evi_of_convex`, `Sec5.decay_after_sublevel_entry`, `Sec5.negPowerEnergy_uniform_minimum`

Depends on: `cp:main`, `prelim:EVIprop`, `tr:negpowers`

## Repairs and bridges

### `FIX.mm-finite-energy` — MM convergence from arbitrary finite-energy data

X a metric space, phi never -inf, lower semicontinuous and weakly geodesically lambda-convex, lambda <= 0, with an EVI_lambda flow S on a set containing dom phi; x in dom phi, T >= 0. There is eta with tau^(-1/4) eta(tau) -> 0 as tau tends to zero through positive values, such that for every 0 < tau <= min(1, 1/(12|lambda|+1)), every exact scheme from x and every t in [0,T], the piecewise constant interpolant and every geodesic interpolant are within eta(tau) of S_t x. No geodesic-space or completeness assumption.

Lean: `Sec2.finiteEnergy_mm_convergence`, `Sec5.finiteEnergyMMFlow_of_flow`, `Sec5.FiniteEnergyMMFlow`, `Sec2.FiniteEnergyMMConvergence`

Depends on: `prelim:MS-error.est`

### `FIX.dini-to-integral` — Dini form of EVI implies the integral form

X a pseudometric space, phi never -inf and lower semicontinuous. A curve that is continuous on (0,inf), has finite energy at positive times and satisfies the upper-right-Dini form of EVI_lambda for every observer of finite energy has locally integrable energy and satisfies the integral form; with the converse the two forms are equivalent for such curves, and a flow in one form is a flow in the other.

Lean: `Sec2.IsEVISolutionDini.isEVISolution`, `Sec2.isEVISolutionDini_iff_isEVISolution`, `Sec2.isEVIFlow_iff_dini_trajectories`, `Sec2.IsEVIFlow.unique_dini`

### `FIX.lam22-endpoint` — Weak convexity forces continuity of E at 0

For d >= 1, X compact convex with nonempty interior and finite convex E on [0,inf): weak geodesic convexity of the relaxed energy forces E to be continuous at 0.

Lean: `LaM22OriginalCompact.continuousWithinAt_zero`, `LaM22Normalization.originalHK_of_continuousAtZero`, `LaM22Normalization.originalSHK_of_continuousAtZero`

### `FIX.quadratic-density` — Repaired quadratic density majorant (LaM22 Prop. 4.6)

Under the hypotheses of Proposition 5.5 with existing minimising steps, 0 < l <= rho0 <= u < inf and E'(c) >= -e*/sqrt(c) for c >= c* > 0, e* >= 0: an explicit quadratic-in-time majorant of the iterated densities.

Lean: `Sec5.cp_density_hk_quadratic`, `Sec5.cp_density_hk_quadratic_step`

Depends on: `cp:density-hk`

### `FIX.sublevel-regularity` — Regularity of sublevel solutions

A base solution is in AC^2([0,T]) with ∫|u'|^2 <= phi(u(0)) - phi(u(T)) and locally Lipschitz on (0,inf).

Lean: `Sec8.IsBaseSolution.sub_restrict_locallyLipschitzOn`, `sub_restrict_ae_metricSpeed`, `sub_restrict_action`, `sub_restrict_ac2`, `sub_restrict_metricSpeed_minimal`, `Sec8.sub_abstract_regularity`

## Manuscript §6: HK flow on unbounded domains

### `hk:growth` — One-step growth bound for HK (Lemma 6.2)

For e0 > -inf and 1 + 2 tau e0 > 0, a minimiser of the HK step from rho0 L satisfies q <= (1 + 2 tau e0)^{-1} chi a.e.: mass grows by at most a fixed factor.

Lean: `Sec6.hk_growth_optimal_plan`, `Sec6.hk_growth_monge_step`, `Sec6.hk_growth_mass_of_step`, `Sec6.hk_growth_zero_source`, `Sec6.hk_step_mem_dom_of_lower_slope`, `hk_growth`

Depends on: `E16`, `E4`, `prelim:dominated`, `prelim:energy`

### `hk:tight` — Uniform bounds and tightness (Proposition 6.3)

The flows on Omega_R satisfy uniform mass and energy bounds for every finite-energy datum. If supp mu_0 is contained in Omega_{R_0}, their tail outside B_rho is at most C_1/rho for rho > 0 with rho >= 2R_0.

Lean: `Sec6.hk_tight_ball_subdomain_all_dimensions`, `Sec6.hk_tight_ball_subdomain`, `Sec6.hk_tight_compact_measure`, `Sec6.hk_tight_of_finiteEnergyMMFlow`, `Sec6.HKFlowTightBounds`

Depends on: `cp:density-hk`, `cp:main`, `cp:recovery`, `hk:growth`

### `hk:comparison` — Comparison with truncated observers (Lemma 6.4)

Two curves with the same start that satisfy EVI against restricted sets of observers stay close, with an explicit constant.

Lean: `hk_comparison`

Depends on: `MuS20.EVI`

### `hk:cauchy` — Cauchy estimate for the flows on balls (Proposition 6.5)

The flows on Omega_R from the same datum form a Cauchy family as R -> inf, with an explicit rate.

Lean: `Sec6.hk_cauchy_euclidean`, `hk_cauchy`

Depends on: `P6→`, `hk:comparison`, `hk:tight`, `prelim:trunc`

### `hk:main` — HK flow on unbounded domains (Theorem 6.1)

Omega in R^d closed convex with nonempty interior, possibly unbounded; E convex, continuous at 0, E(0)=0; (H1) e0 > -inf; (H2) E satisfies the condition of Theorem 2.11 with constant lambda. Then for every mu0 in the closure of dom E in M(Omega) there is a unique EVI_lambda solution; the solutions form a lambda-contractive semigroup, and the flows on Omega intersected with the closed ball of radius R about 0, started at P_R mu0, converge to it uniformly on [0,T].

Lean: `Sec6.hk_main_euclidean`, `hk_main`, `Exhaustion.main`

Depends on: `E7`, `MuS20.EVI`, `P6→`, `R6`, `cp:main`, `hk:cauchy`, `prelim:LMS.suff`, `prelim:energy`, `prelim:lsc`, `prelim:normalise`, `prelim:trunc`

### `hk:minimiser` — Existence of exact minimisers on M(Omega) (Lemma 6.6)

Let Omega be a closed convex subset of R^d with nonempty interior. Let E be convex on [0,infinity), continuous at 0, with E(0)=0 and finite e0=E'(0+). For tau > 0 with 1 + 2 tau e0 > 0, the HK step functional has a minimiser for every finite measure on Omega.

Lean: `Sec6.hk_minimiser_measure`, `Sec6.hk_minimiser_measure_mem_dom`, `Sec6.hk_minimiser_measure_subdomain`, `hk_minimiser`

Depends on: `P6.3`, `prelim:energy`, `prelim:split`

### `hk:mm` — Exact minimizing movements on M(Omega) (Theorem 6.7)

Under Theorem 6.1, with lambda_0 = min{lambda,0}, 0 < tau < 1, -12 lambda_0 tau <= 1, 1 + 2 tau e0 > 0: every finite-energy datum admits exact steps on M(Omega); every scheme satisfies the two estimates of Theorem 2.18(a) with lambda_0 and converges locally uniformly to the flow from a fixed finite-energy datum; for infinite-energy data, suitably chosen finite-energy initial values give convergence.

Lean: `Sec6.hk_mm_euclidean`, `Sec6.hk_mm_quarter_bound_euclidean`, `hk_mm'`, `hk_exists_scheme`

Depends on: `hk:main`, `hk:minimiser`, `prelim:MS-error`, `prelim:envelope`

## Manuscript §7: SHK flow on unbounded domains

### `shk:energy` — Energy comparison for equal masses (Lemma 7.2)

For E with bounded derivative and nu, mu of equal mass: |E(nu) - E(mu)| is controlled by omega times the mass of (nu - mu)^+; cut-and-renormalise bound.

Lean: `Sec7.shk_eq_energy_measures`, `Sec2.prelim_eq_truncEs`

Depends on: `prelim:energy`

### `shk:growth` — Growth bound for one SHK step (Lemma 7.3)

For an SHK minimising step of size tau > 0 from a finite-energy probability, (G1) and the source-set (G2) for a supplied optimal pair give the pointwise growth bound when omega >= 0 and 3 tau omega < 1.

Lean: `Sec7.shk_growth_optimal_plan`, `Sec7.shk_growth_monge_of_source_variation`, `Sec7.shk_growth_plan_of_bounded_slopes`, `Sec7.shk_eq_onestep_of_bounded_slopes`, `shk_growth`

Depends on: `E16`, `E4`, `S2`, `shk:energy`

### `shk:tight` — Tightness uniformly in R on the sphere (Proposition 7.4)

The SHK flows on Omega_R from a compactly supported probability have tails bounded uniformly in R.

Lean: `Sec7.shk_tight_ball_subdomain`

Depends on: `S3.geo`, `cp:density-shk`, `cp:main`, `cp:recovery`, `hk:tight`, `shk:growth`

### `shk:farcut` — Normalised far cut with sharp constant (Lemma 7.6)

Removing the far part of a probability and renormalising changes SHK by an explicit amount under the sharp condition a I >= 2 sqrt(a eps); the constant 2 is optimal.

Lean: `EVIPaper.Sec7.SharpFarCut.shk_farcut_preimage_ball`

Depends on: `S2`, `prelim:split`

### `shk:minimiser` — Existence of minimisers on P(Omega) (Lemma 7.8)

Let Omega be a closed convex subset of R^d with nonempty interior. Let E be convex on [0,infinity), continuous at 0, with E(0)=0 and finite endpoint slopes e0 and L. Set omega = L - e0. For tau > 0 with 3 tau omega < 1, the SHK step functional has a minimiser for every probability on Omega.

Lean: `Sec7.shk_minimiser_measure`, `Sec7.shk_minimiser_measure_subdomain`

Depends on: `M5`, `prelim:lsc`, `prelim:split`, `shk:energy`, `shk:farcut`

### `shk:cauchy` — Cauchy property on the sphere (Proposition 7.5)

The SHK flows on Omega_R from the same datum form a Cauchy family as R -> inf.

Lean: `Sec7.shk_cauchy_euclidean`, `shk_cauchy`

Depends on: `P7→`, `hk:comparison`, `prelim:trunc`, `shk:tight`

### `shk:main` — Spherical flow on unbounded domains (Theorem 7.1)

Omega in R^d closed convex with nonempty interior, possibly unbounded; E convex, continuous at 0, E(0)=0, with bounded derivative (e0 > -inf and E'_inf < inf), omega = E'_inf - e0; E satisfies the condition of Theorem 2.11 with constant Lambda; lambda = Lambda - 2 E'_inf. Then for every nu0 in P(Omega) there is a unique EVI_lambda solution of (P(Omega), E, SHK) starting at nu0.

Lean: `Sec7.shk_main_euclidean`, `shk_main`

Depends on: `MuS20.EVI`, `P7→`, `R6`, `S3.top`, `cp:main`, `prelim:LMS.suff`, `prelim:lsc`, `prelim:trunc`, `shk:cauchy`, `tr:global`

### `shk:mm` — Exact minimizing movements on P(Omega) (Theorem 7.9)

Under Theorem 7.1, lambda_0 = min{lambda,0}, 0 < tau < 1, 3 tau omega < 1, -12 lambda_0 tau <= 1: exact schemes exist from every probability and satisfy Theorem 2.18(a) with SHK and lambda_0; 0 <= E(nu0) - E_sigma(nu0) <= omega; every scheme converges locally uniformly to the flow, with error O(tau^{1/4}), or O(tau^{1/2}) for finite initial slope.

Lean: `Sec7.shk_mm_euclidean`, `Sec7.shk_envelope_euclidean`, `shk_mm'`

Depends on: `S3.geo`, `prelim:MS-error`, `prelim:envelope`, `shk:main`, `shk:minimiser`, `tr:global`

## Manuscript §8: sublevel EVI and power energies

### `sub:restrict` — Restriction to a sublevel (Lemma 8.3)

A continuous curve in a sublevel satisfying the EVI with constant kappa against observers of the sublevel is unique, contracts, has nonincreasing energy and is regular.

Lean: `sub_restrict`, `Sec8.IsBaseSolution.sub_restrict_ac2`, `sub_restrict_action`, `sub_restrict_locallyLipschitzOn`

Depends on: `FIX.sublevel-regularity`, `MuS20.EVI`

### `sub:abstract` — Generation under sublevel semiconvexity (Theorem 8.4)

Complete geodesic metric space, phi proper, lsc, satisfying (SL) (Definition 8.1, with level constants lambda_c and bound g), nested A_j in dom |d phi| with (A1)-(A3) of Section 8. Then there is a unique family S_t: dom phi -> dom phi such that (i) t -> S_t x is a sublevel solution for every level c >= phi(x); (ii) contraction with constant lambda_c on {phi <= c}; (iii) semigroup, nonincreasing energy, trajectories locally Lipschitz on (0,inf) and AC^2 on [0,T]; (iv), (v) as stated (see sub:abstract).

Lean: `sub_abstract`, `Sec8.sub_abstract_regularity`

Depends on: `FIX.dini-to-integral`, `cp:abstract`, `cp:approxEVI`, `cp:error`, `cp:euler`, `sub:restrict`

### `sub:mm` — Convergence of the scheme from finite-energy data (Theorem 8.6)

Geodesic metric space, phi proper lsc with (SL), x in dom phi, c = phi(x), l = -lambda_c; assume (a) a continuous semigroup S_t on X_c whose trajectories satisfy (8.4) with C = c and kappa = lambda_c for every observer in X_c. The sublevel infimum m = inf_{X_c} phi is finite. Put B = c - m. Take 0 < tau <= 1 with 12 l tau <= 1 and an exact scheme in X starting at x. Then for every T > 0, sup_{0<=t<=T} d(S_t x, U_tau(t)) <= C_{T,l} sqrt(B) tau^{1/4}, and every geodesic interpolant satisfies the same bound plus sqrt(2 tau B).

Lean: `sub_mm`, `sub_mm_geodesic`

Depends on: `prelim:MS-error.est`, `sub:restrict`

### `sub:growth` — Growth bound for bounded densities (Lemma 8.10)

For power energies on compact X and m <= rho0 <= M, a step of the SHK scheme satisfies growth, (G1), (G2) and normalisation estimates with level-dependent constants.

Lean: `Sec8.sub_growth_optimal_plan`, `Sec8.sub_growth_monge_step`

Depends on: `cp:density-shk`, `shk:growth`

### `sub:resolvent` — Exact minimisers of the power step on unbounded domains (Theorem 8.9)

Omega in R^d closed convex with nonempty interior, E a sum of powers, nu0 in P(Omega) with c = E(nu0) < inf. Then c > 0, and for every tau > 0 with 2^{p+6} tau c <= 1 the functional SHK^2(nu0, .)/(2 tau) + E attains its minimum on P(Omega); every minimiser has energy <= c, so the scheme with step tau exists for all steps.

Lean: `Sec8.sub_resolvent_measure`, `Sec8.sub_resolvent_extend_measure`, `Sec8.sub_resolvent_measure_subdomain`, `Sec8.powerRelaxedEnergy_pos_probability`

Depends on: `M5`, `prelim:lsc`, `prelim:split`, `shk:farcut`

### `sub:powers-compact` — Sublevel EVI flow for sums of powers, bounded and unbounded domains (Theorem 8.7)

Omega in R^d closed convex with nonempty interior, bounded or unbounded; E a sum of powers as in Theorem 3.8, lambda_c = -p 2^{p+1} c. There is a unique family S_t on dom E = {rho L in P(Omega): rho in L^p} with: (i) sublevel EVI (8.14) for every level c >= E(nu0) and observers with E(w) <= c; (ii) contraction with lambda_c on sublevels; (iii) semigroup, trajectories locally Lipschitz on (0,inf) and AC^2, uniqueness; (iv) set c = E(nu0) and l = p 2^{p+1} c. For tau in (0,1] with 12 l tau <= 1, and also 2^{p+6} tau c <= 1 on unbounded domains, exact schemes exist. On [0,T] the piecewise constant interpolant has error at most D = C_{T,l} sqrt(c) tau^{1/4}, and every geodesic interpolant has error at most D + sqrt(2 tau c); (v) for an initial density bounded by M and supported in the closed ball of radius R_0 on unbounded Omega, the flows on Omega intersected with the closed ball of radius R about 0 converge uniformly on [0,T] at rate R^{-1/6}. For T > 0 the coefficient and radius threshold depend only on T, p, R_0 and the derivative of E at M.

Lean: `Sec8.sub_powers_compact_euclidean`, `Sec8.sub_powers_unbdd_euclidean`, `Sec8.sub_powers_unbdd_rate_euclidean`, `sub_powers_compact`, `sub_powers_unbdd`

Depends on: `FIX.sublevel-regularity`, `P8→`, `S3.geo`, `S3.top`, `cp:density-shk`, `cp:deriv`, `cp:exist`, `cp:recovery`, `cp:semiconc`, `hk:comparison`, `prelim:lsc`, `prelim:trunc`, `shk:tight`, `sub:abstract`, `sub:growth`, `sub:mm`, `sub:resolvent`, `sub:restrict`, `tr:powers`

### `sub:linear-extension` — Extension under a linear bound on the sublevel constants (Theorem 8.12)

Complete metric space, phi proper, lsc, bounded below by m; c -> lambda_c <= 0 nonincreasing with -lambda_c <= A(c-m)+B for c >= m, A > 0, B >= 0; (S_t) a semigroup on dom phi with S_0 = id whose trajectories are continuous, have phi(S_t x) <= phi(x) and satisfy the sublevel EVI for every c >= phi(x), observers in the sublevel and 0 <= s < t. Then (S_t) extends uniquely by continuity to a semigroup on the closure D of dom phi; for x in D the trajectory is the unique continuous curve from x that has finite energy and follows S at positive times; positive-time shifts satisfy the sublevel EVI; for w in dom phi and M = (3/2)(phi(w)-m) + B/(2A): phi(S_t x) - m <= 2M + d^2(x,w)/t for d^2(x,w) < 1/A, t > 0; on the closed ball d^2(x,w) <= 1/(2A) the map S_t has Lipschitz constant exp(7/4 - lambda_{m+6M+4}(t - tau)_+), tau = 1/(8A(M+1)).

Lean: `linear_sublevel_extension_unique`, `IsLinearSublevelExtensionOn.energy_all_time`, `IsLinearSublevelExtensionOn.stability_closed_ball`, `IsLinearSublevelExtensionOn.energy_closed_ball`, `IsLinearSublevelExtensionOn.shift_solution`, `IsLinearSublevelExtensionOn.continuousOn_unique_map`

Depends on: `sub:restrict`

### `sub:powers-measure-data` — Sums of powers from arbitrary probabilities (Corollary 8.13)

Omega in R^d closed convex with nonempty interior, bounded or unbounded; E a sum of powers as in (8.10), p = max p_i, A = p 2^{p+1}. The flow of Theorem 8.7 extends uniquely by continuity to (P(Omega), SHK). For every initial probability nu_0 the measure u(t) has an L^p density at every t > 0; for w in dom E with SHK^2(nu_0,w) < 1/A: E(u(t)) <= 3E(w) + SHK^2(nu_0,w)/t; for s > 0 the shift satisfies (8.14) for every c >= E(u(s)) and observers of energy at most c.

Lean: `Sec8.sub_powers_measure_data`, `Sec8.sub_powers_unbdd_regularizing_extension`, `Sec8.sub_powers_compact_regularizing_extension_of_linear_sublevels`, `IsLinearSublevelExtensionOn.power_energy_all_time`, `IsLinearSublevelExtensionOn.continuous_unique_map`, `powerEuclideanEnergy_mem_dom_iff_memLp`

Depends on: `prelim:cone`, `sub:linear-extension`, `sub:powers-compact`

### `sub:poincare` — Poincare inequality on a convex body (Lemma 8.14)

Omega in R^d, d >= 1, compact convex with nonempty interior U. For w in H^1(U) with mean value w-bar: int_U (w - w-bar)^2 <= 2^{d-1} (diam Omega)^2 int_U |grad w|^2.

Lean: `Sec8.ConvexPoincare.weak`

### `sub:variance` — A variance inequality for powers (Lemma 8.15)

mu a probability measure, p > 1, r >= 0 with integral 1 and w = r^{p-1/2} in L^2(mu), m the mean of w. Then int r^p dmu - 1 <= max{1/2, p-1} int (w-m)^2 dmu.

Lean: `Sec8.power_variance`

### `sub:hellinger` — Distance to equilibrium and energy (Lemma 8.16)

p > 1, nu = rho Leb a probability on Omega with rho in L^p. Then HK^2(nu, normalised Lebesgue) <= int (sqrt rho - |Omega|^{-1/2})^2 <= |Omega|^{p-1}/(p-1) (int rho^p - |Omega|^{1-p}).

Lean: `Sec8.power_equilibrium_distance`

Depends on: `prelim:tg`

### `sub:decay` — Exponential convergence of sums of powers (Theorem 8.17)

Omega in R^d, d >= 1, compact convex with nonempty interior; E a sum of powers with positive coefficients alpha_i and exponents p_i > 1; u(t) the flow of Corollary 8.13 from an arbitrary probability; G(t) the energy gap to the normalised Lebesgue measure; kappa = C_P^{-2} min_i 4 alpha_i p_i^2 (p_i-1)^2 / ((2p_i-1)^2 max{1/2, p_i-1} |Omega|^{p_i-1}), C_P^2 = 2^{d-1} diam^2. Then G(t) <= exp(-kappa (t-t_0)) G(t_0) for 0 < t_0 <= t, and for every t > 0 and every i: SHK^2(u(t), equilibrium) <= (pi^2/8) HK^2 <= pi^2 |Omega|^{p_i-1} G(t) / (8 alpha_i (p_i-1)).

Lean: `Sec8.sub_powers_decay`, `Sec8.sub_powers_density_h1`, `Sec8.sub_powers_density_l1`, `Sec8.IsBaseSolution.exp_decay_of_slope_gap`

Depends on: `prelim:cone`, `prelim:tg`, `sub:hellinger`, `sub:poincare`, `sub:powers-measure-data`, `sub:restrict`, `sub:variance`
