# Standalone Lean proofs

The original 44 files in the tables below were compiled and indexed by codex on
2026-11-19. Each was checked
independently with Lean 4.35.0 against the same revision of the canonical
development, `81e87197af48b0fabb5715eefb30d18aa4d341e1` of the private development
(checkpoint 4z). The Theorem 6.6 replay files now import the canonical proofs from 4cw.
The source files live outside the
`EVIPaper` library target. A file proves the mathematical statement in its
own hypotheses. The broader result that cites it may still require a paper proof.

The files prefixed `check_` were written by antigravity. The remaining proofs
and the [G1 paper note](G1.md) were written by codex. The note includes the
improved observer constant in §6 and the sharp normed-square constant in §8.
Its local links point to the archived proofs and their axiom reports. The Lean files can be checked from the Lean repository
alone.

## Theorem 6.6 of Laschos–Mielke

codex, 2026-11-27. In positive dimension, weak geodesic convexity of the original energy on either HK or SHK forces a finite convex density on the closed half-line to be right-continuous at zero. For each positive-dimensional compact convex Euclidean domain with nonempty interior, the original HK and SHK theorems now follow for the induced Lebesgue measure. The source's HK flow takes values in finite measures. Every finite-energy datum admits exact schemes for sufficiently small positive HK steps and every positive SHK step. Their geodesic interpolants converge to the unique complete EVI flow on each bounded time interval. [Canonical statements](../EVIPaper/Inst/Sec6/LaM22OriginalCompact.lean)

The zero-dimensional HK regression gives a convex energy with no EVI solution starting from the zero measure and no first minimizing step. [Singleton proof](../tools/LaM22EndpointBoundary.lean)

The files below replay named axioms after a normal `lake build`.

| Proof | Replay |
|---|---|
| Finite energy shifts and the exact contribution of the scalar jump on vacuum | [Normalization](sources/LaM22Normalization.lean) |
| Marginal density bounds for the small mass, and conversion of spherical midpoints to HK | [Small component](sources/LaM22SmallComponent.lean) |
| Two shrinking-mass tests and the strict reference-volume gap | [Test measures](sources/LaM22TestMeasures.lean) |
| A globally optimal two-block plan and classification of every optimal cone pair | [Optimality](sources/LaM22BlockOptimality.lean) |
| Confinement for every metric midpoint, including degenerate segments | [Midpoint support](sources/LaM22MidpointSupport.lean) |
| Right continuity from weak convexity and the two original Theorem 6.6 statements | [Final assembly](sources/LaM22OriginalCompact.lean) |

## Source papers

| Lean file | Statement checked |
|---|---|
| [ZeroEndpoint](sources/ZeroEndpoint.lean) | Equality in the radial mass bound determines the intermediate measure. The unique HK geodesic from zero to μ is t²μ, including μ = 0. |
| [ConeWeakDuality](sources/ConeWeakDuality.lean) | The pointwise cosine-product bound for nonnegative factors implies weak duality for measurable, integrable endpoint potentials. The interior-time version gives the lower bound needed in Theorem 5.4. |
| [TwoInitialPoints](sources/TwoInitialPoints.lean) | The weighted comparison for two admissible interpolations with possibly different initial data includes the initial distance and the integrated errors of both schemes. |
| [ReferenceVolume](sources/ReferenceVolume.lean) | For a fixed δ, normalization preserves the claimed density bands precisely at unit reference mass when arbitrarily small sets of positive measure exist. The singleton has a different exact interval. |
| [RescaledGeodesic](sources/RescaledGeodesic.lean) | The rescaling obeys the two-time distance law, allowing a constant image. A bent path satisfies endpoint-distance tests and fails the two-time test. |
| [GeodesicDiagonal](sources/GeodesicDiagonal.lean) | Positive speed rules out an equal-endpoint geodesic. Allowing constant paths gives exactly the comparison condition for distinct pairs plus the automatic diagonal case. |
| [EndpointFactors](sources/EndpointFactors.lean) | On the unit-speed radial segment with radii 1 and 2, the true rescaled endpoint distance and the printed endpoint factor in the proof of Proposition 2.8 differ. |
| [EndpointContact](sources/EndpointContact.lean) | Explicit semicontinuous admissible potentials have endpoint contact sets that fail to be closed. |
| [EndpointMaps](sources/EndpointMaps.lean) | Explicit transport maps are discontinuous at the endpoint target times. The file checks the contact, weights, supports and the endpoint composition identities in the example. |
| [ContactEstimates](sources/ContactEstimates.lean) | An interior contact point violates the printed lower quadratic estimate and its resulting Lipschitz constant. Translating the slope by the quadratic gradient gives the corrected supporting inequality. |
| [MarginalPerspective](sources/MarginalPerspective.lean) | Minimizing the scalar marginal perspective over nonnegative transported mass gives the squared cone cost also at the apex and cutoff. Restricting to strictly positive mass can change the value at the apex. |
| [Thickening](sources/Thickening.lean) | Two separated atoms and a diagonal zero-cost LET plan violate LaM19 (4.2) if the neighborhood requires closeness to every point of A. |
| [LETEndpoints](sources/LETEndpoints.lean) | At a zero endpoint the zero base plan is the unique LET optimizer, its value is HK² and the zero-factor scaling law holds. A cutoff atom can have infinite objective. |

## G1 geometry

| Lean file | Statement checked |
|---|---|
| [ObserverSelection](geometry/ObserverSelection.lean) | A local observer comparison extends to a farther observer. The full-radius estimate gives K max(1, (D₀ + D₁)/(R − D₀)). A normed-square example distinguishes the selected-geodesic and all-geodesics hypotheses. |
| [NormComparison](geometry/NormComparison.lean) | Straight segments in the specified normed square satisfy the comparison with K = 3. The forced midpoint gives the matching lower bound even with existential geodesic choice. |
| [ConeAngle](geometry/ConeAngle.lean) | The normalized polar angle of a positive-radius cone chord factors through sinc and has the stated limit at zero opening angle. |
| [G1Bounds](geometry/G1Bounds.lean) | A radial midpoint distinguishes the bare squared-distance bound from the curvature-weighted bound. The full weighted term satisfies the corrected estimate. |
| [check_g1_prop27_and_constants](geometry/check_g1_prop27_and_constants.lean) | The trigonometric inequalities, planar weights and sine defect give the scalar steps of Proposition 2.7 and the inequalities for the explicit G1 constants. |

## Measures and topology

| Lean file | Statement checked |
|---|---|
| [ContinuityPartition](measures/ContinuityPartition.lean) | A finite measure has a small-diameter countable continuity partition with arbitrarily small mass outside a finite prefix. Radii with only an upper bound can miss an atom. |
| [check_frontier_disjointed](measures/check_frontier_disjointed.lean) | Disjointifying continuity sets preserves null frontiers. Narrow convergence gives convergence of their masses. |
| [check_e7_s3_route](measures/check_e7_s3_route.lean) | Squared HK for rescaled copies of a probability is bounded by the absolute mass difference. Replacing mass supported in a ball by an atom at its centre has an explicit HK bound. |
| [DirectedExhaustion](measures/DirectedExhaustion.lean) | Finite subsets exhaust the real line as a directed family, yet their restrictions of an interval probability are zero. Both distance and linear-energy recovery fail. |
| [ClosedSupport](measures/ClosedSupport.lean) | A Sierpiński-space example has a closed set whose carried finite measures fail to be narrowly closed. |
| [MassBound](measures/MassBound.lean) | For HK convergence the two mass limsups in the LMS18 proof equal the limiting mass. An atomic example checks the distinction from a bound on the first term. |
| [MeasurableLift](measures/MeasurableLift.lean) | The linear cone lift is measurable exactly when its base test is measurable. A Lipschitz test can fail under the trivial σ-algebra. |
| [MinorantCheck](measures/MinorantCheck.lean) | A one-sided intercept choice can miss the desired approximation error. A rational affine minorant with both bounds exists at a positive density with a supporting slope. |
| [RelaxedEnergyTransfer](measures/RelaxedEnergyTransfer.lean) | Narrow lower semicontinuity of the guarded relaxed energy implies both HK and SHK lower semicontinuity. Narrow lower semicontinuity is a hypothesis here. |
| [RestrictionCoefficient](measures/RestrictionCoefficient.lean) | The signed restriction coefficients have an exact comparison and equality criterion, with strictly unequal and equal examples. |
| [ScalingSign](measures/ScalingSign.lean) | For signed radius factors the cross term uses the absolute value of their product. Opposite unit signs on a single nonzero measure contradict the unrestricted printed formula. |

## Manuscript and checkpoint applications

| Lean file | Statement checked |
|---|---|
| [check_sec78_farcut_counterexamples](applications/check_sec78_farcut_counterexamples.lean) | Six checks for Sections 7–8 cover positive retained mass and increased SHK distance and cost under the stated mass and separation hypotheses, plus the interval and step-size calculations. |
| [check_farcut_cone_counterexample](applications/check_farcut_cone_counterexample.lean) | An atom stays at 0 while a second atom moves from 2 to 3. Cutting the atom at 3 strictly increases the cone-defined HK distance. |
| [SharpFarCut](applications/SharpFarCut.lean) | For actual probabilities the normalized far cut has a quantitative gain under the factor-two threshold. A two-site family proves that no smaller factor suffices. |
| [FarCutBranches](applications/FarCutBranches.lean) | The two scalar alternatives for Theorem 8.9 give their stated coefficient bounds, including ε = 0. The distance comparison supplies positive retained mass before normalization. |
| [FarCutEndpoints](applications/FarCutEndpoints.lean) | Characterizes positivity and vanishing of the HK cut correction, handles a null target cut and exhibits an attaining far atom. |
| [FarCutReview](applications/FarCutReview.lean) | The two free plan weights in the moving-tail example can be minimized explicitly. Discarding the moving tail raises the cost. The file also proves the all-target-far lower bound. |
| [NegativeSqrt](applications/NegativeSqrt.lean) | On a closed half-line, the density integrand −√c and a probability density give an infinite negative part despite a finite recession slope. |
| [UncoupledSource](applications/UncoupledSource.lean) | For source δ₀ + δ₁ and plan δ₍₀,₀₎, keeping the whole target selects exactly δ₀ under the LET density prescription. |
| [CutoffSourceAtoms](applications/CutoffSourceAtoms.lean) | After splitting a right-angle cone atom into its two apex legs, the source homogeneous marginal selected by its target singleton is zero. |
| [CutoffSelectedSource](applications/CutoffSelectedSource.lean) | For any finite cone plan, the cutoff plan’s selected homogeneous source has zero mass outside the open π/2-neighborhood. Given an optimizer, one optimal representative works for every measurable target at once. |
| [OptimalPlanParts](applications/OptimalPlanParts.lean) | If the sum of two admissible finite cone plans is optimal for the summed endpoints, both pieces are optimal for their own endpoints and the squared distances add. |
| [AppendixScope](applications/AppendixScope.lean) | Checks the real LET cost below the cutoff and both the concentration and ball mass bounds for the LET-selected source. |
| [MetricAppendix](applications/MetricAppendix.lean) | The unit-mass sphere cannot itself carry the cone mass axiom. Proportional finite measures have explicit optimal cone plans and radial geodesics. The original filename was also AppendixScope.lean. |
| [AmbientTruncation](applications/AmbientTruncation.lean) | Restrictions to growing ambient closed balls recover HK distance and guarded signed energy on a subdomain even when the ball centre lies outside it. |
| [GuardScope](applications/GuardScope.lean) | The metric cone exists before choosing an energy. At slope −∞ at zero, a block of fixed positive mass can have arbitrarily large negative cost per mass. |

## Reproduction

With the project dependencies already built, run the following from the Lean
repository root. 

```sh
nice -n 10 lake env python3 -B audits/check.py --jobs 3 --logs logs/standalone-audits
```

The runner compiles the original source of each proof with warnings treated
as errors. It imports the resulting module in isolation and checks the
transitive axioms of every declaration recorded in that module, including
private and generated declarations. The allowlist is `propext`,
`Classical.choice` and `Quot.sound`. The right-angle example also imports
the [checkpoint boundary checks](../tools/AngularCutoffChecks.lean), which the
runner builds in a temporary directory.
