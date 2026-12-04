module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Geodesic
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.Cone
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec2.LMSZeroSlope
public import EVIPaper.Sec2.EVI
public import EVIPaper.Sec2.MS.RealTools
public import EVIPaper.Sec2.MS.Contraction
public import EVIPaper.Sec2.MS.Energy
public import EVIPaper.Sec2.MS.Convex
public import EVIPaper.Sec2.MS.Flow
public import EVIPaper.Sec2.MS.Slope
public import EVIPaper.Sec2.MS.Regular
public import EVIPaper.Sec2.MS.Apriori
public import EVIPaper.Sec2.MS.Error
public import EVIPaper.Sec3.Planar
public import EVIPaper.Sec3.Transfer
public import EVIPaper.Sec3.Recession
public import EVIPaper.Sec3.Powers
public import EVIPaper.Sec3.Obstruction
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.PositivePowers -- codex, checkpoint 4au
public import EVIPaper.Sec4.Criterion
public import EVIPaper.Sec4.Mixture
public import EVIPaper.Sec4.Kernel
public import EVIPaper.Sec4.Consequences
public import EVIPaper.Sec4.Bernstein
public import EVIPaper.Sec4.BernsteinRegularity
public import EVIPaper.Sec4.Stieltjes
public import EVIPaper.Sec4.BernsteinAtoms
public import EVIPaper.Sec4.BernsteinAsymptotics
public import EVIPaper.Sec4.OneFunction
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.ExpSqrtExample
public import EVIPaper.Sec4.EndpointSlopes
public import EVIPaper.Sec4.NonsmoothSecants
public import EVIPaper.Sec4.NegativePowers
public import EVIPaper.Sec4.Slopes
public import EVIPaper.Sec4.ShiftedPowers
public import EVIPaper.Sec4.ShiftedPowerCriterion
public import EVIPaper.Sec4.DimensionTwoExamples
public import EVIPaper.Sec4.CriticalShiftedPowers
public import EVIPaper.Sec4.OneDim
public import EVIPaper.Sec4.Composites
public import EVIPaper.Sec5.Geometry
public import EVIPaper.Sec5.ErrorIntegral
public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.ExError
public import EVIPaper.Sec5.Comparison
public import EVIPaper.Sec5.Cauchy
public import EVIPaper.Sec5.Limit
public import EVIPaper.Sec5.Generation
public import EVIPaper.Sec5.Compact
public import EVIPaper.Sec5.MSDischarge
public import EVIPaper.Sec5.MSCounterexamples
public import EVIPaper.Sec6.Comparison
public import EVIPaper.Sec6.EVILimits
public import EVIPaper.Sec6.Exhaustion
public import EVIPaper.Sec6.Growth
public import EVIPaper.Sec6.Minimiser
public import EVIPaper.Sec6.MSDischarge
public import EVIPaper.Sec7.Growth
public import EVIPaper.Sec7.FarCut
public import EVIPaper.Sec7.Exhaustion
public import EVIPaper.Sec7.MSDischarge
public import EVIPaper.Sec8.Sublevel
public import EVIPaper.Sec8.SublevelEnergyShift
public import EVIPaper.Sec8.Generation
public import EVIPaper.Sec8.Scheme
public import EVIPaper.Sec8.Powers
public import EVIPaper.Sec8.PowerStepAngles
public import EVIPaper.Sec8.PowerDensityBarrier
public import EVIPaper.Sec8.SHKMeasureDomination -- codex, D2–D3 (3.7)
public import EVIPaper.Sec8.PressureTimeMeasurability -- antigravity, codex, compact pressure
public import EVIPaper.Sec8.PressureGradientBochner -- antigravity, codex, compact weak gradients
public import EVIPaper.Sec8.PressureTimeSigmaFinite -- antigravity, codex
public import EVIPaper.Sec8.PressureGradientBochnerUnbounded -- antigravity, codex
public import EVIPaper.Sec8.Main
public import EVIPaper.Sec8.InstantCreationSequence

/- Foundation checkpoint imports: codex, 2026-11-17. -/
public import EVIPaper.Found.Defs.Energy
public import EVIPaper.Found.G.Cone
public import EVIPaper.Found.G.Convexity
public import EVIPaper.Found.G.Geodesic
public import EVIPaper.Found.G.Geometry
public import EVIPaper.Found.G.HKAlgebra
public import EVIPaper.Found.G.Planar
public import EVIPaper.Found.G.Transfer
public import EVIPaper.Found.R.Energy
public import EVIPaper.Found.R.LMSCurvature  -- codex
public import EVIPaper.Found.R.DualFactors  -- codex
public import EVIPaper.Contracts.LMS

public import EVIPaper.Found.Defs.Measures
public import EVIPaper.Found.Defs.PhysicalCone
public import EVIPaper.Found.Defs.RelaxedEnergy
public import EVIPaper.Found.Defs.Transport
public import EVIPaper.Found.Defs.LogEntropyTransport
public import EVIPaper.Found.E.FiniteCost
public import EVIPaper.Found.G.PhysicalCost
public import EVIPaper.Found.G.RadialTrigonometry  -- codex
public import EVIPaper.Found.G.RadialArctanRegularity  -- codex
public import EVIPaper.Found.G.RadialArctanSmooth  -- codex
public import EVIPaper.Found.G.SmoothDeterminant  -- codex
public import EVIPaper.Found.G.QuadraticJet  -- codex
public import EVIPaper.Found.G.DeterminantSecondDerivative  -- codex
public import EVIPaper.Found.G.SymmetricTraceCurvature  -- codex
public import EVIPaper.Found.G.LogCosContact  -- codex
-- codex, checkpoint 4ba. Forward generalized Hopf–Lax evolution.
public import EVIPaper.Found.G.HopfLaxKernel
public import EVIPaper.Found.G.HopfLaxRay
public import EVIPaper.Found.G.HopfLaxTime
public import EVIPaper.Found.G.HopfLaxAttainment
public import EVIPaper.Found.G.HopfLaxBounds
public import EVIPaper.Found.G.HopfLaxSpatial
public import EVIPaper.Found.G.HopfLaxDynamic
public import EVIPaper.Found.G.PhysicalConeInterpolation

-- codex: Euclidean physical-cone semiconcavity (4cb).
public import EVIPaper.Found.G.RadialCosineLine
public import EVIPaper.Found.G.PhysicalChordPolarCalculus
public import EVIPaper.Found.G.PhysicalChordCurvature
public import EVIPaper.Found.G.PhysicalChordGeometry
public import EVIPaper.Found.G.PhysicalChordGeodesic
public import EVIPaper.Found.G.PhysicalConeRadialLaw
public import EVIPaper.Found.G.PhysicalChordExplicit
public import EVIPaper.Found.G.PhysicalChordSemiconcavity
public import EVIPaper.Found.G.PhysicalChordSecondDerivative
public import EVIPaper.Found.G.HopfLaxOptimality
public import EVIPaper.Found.G.BackwardHopfLax  -- codex
public import EVIPaper.Found.G.BackwardHopfLaxBounds  -- codex
public import EVIPaper.Found.G.HopfLaxExtendedRegularity  -- codex
public import EVIPaper.Found.G.HopfLaxContactTarget  -- codex
public import EVIPaper.Found.G.ContactSandwich  -- codex
public import EVIPaper.Found.G.ContactGradientBounds  -- codex
public import EVIPaper.Found.G.CyclicLinearSymmetry  -- codex
public import EVIPaper.Found.M.ContactDensity  -- codex
public import EVIPaper.Found.M.FullDensityDifferential  -- codex
public import EVIPaper.Found.M.MeasurableFullDensity  -- codex
public import EVIPaper.Found.M.FullDensityJacobian  -- codex
public import EVIPaper.Found.G.ContactDifferentialSymmetry  -- codex
public import EVIPaper.Found.M.Homogeneous
public import EVIPaper.Found.M.FinitePlans
public import EVIPaper.Found.M.FiniteProkhorov  -- codex
public import EVIPaper.Found.M.ConeTightness  -- codex
public import EVIPaper.Found.M.FiniteGluing
public import EVIPaper.Found.R.RelaxedEnergy

public import EVIPaper.Found.G.PhysicalMetric
public import EVIPaper.Found.G.PhysicalTopology
public import EVIPaper.Found.G.PhysicalComplete
public import EVIPaper.Found.Defs.PhysicalScale
public import EVIPaper.Found.G.PhysicalScaling
public import EVIPaper.Found.M.RadialMoments
public import EVIPaper.Found.Defs.HomogeneousTest
public import EVIPaper.Found.M.HomogeneousCalculus
public import EVIPaper.Found.Defs.PlanNormalization
public import EVIPaper.Found.M.PlanNormalization

public import EVIPaper.Found.M.ApexPlans
public import EVIPaper.Found.M.HomogeneousGluing
public import EVIPaper.Found.M.SquareIntegral
public import EVIPaper.Found.M.TransportGrowth  -- codex
public import EVIPaper.Found.M.NonsingularArea  -- codex
public import EVIPaper.Found.E.Triangle
public import EVIPaper.Found.M.PlanOperations
public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.G.RadialCostBounds
public import EVIPaper.Found.M.SquareComparison
public import EVIPaper.Found.M.PlanMass
public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.E.WeakDuality  -- codex
public import EVIPaper.Found.E.BorelWeakDuality  -- codex
-- codex, checkpoint 4ba. Forward generalized Hopf–Lax evolution.
public import EVIPaper.Found.E.HopfLaxCone
public import EVIPaper.Found.E.ForwardHopfLax
public import EVIPaper.Found.E.HopfLaxSemigroup
public import EVIPaper.Found.E.HopfLaxRadialContact
public import EVIPaper.Found.E.HopfLaxFlowOptimality
public import EVIPaper.Found.E.HopfLaxConcat
public import EVIPaper.Found.E.HopfLaxGeodesic
public import EVIPaper.Found.E.HopfLaxConeAttainment
public import EVIPaper.Found.E.BackwardHopfLaxFlow  -- codex
public import EVIPaper.Found.E.BackwardHopfLaxConcat  -- codex
public import EVIPaper.Found.E.BackwardHopfLaxOptimality  -- codex
public import EVIPaper.Found.E.HopfLaxContactOrder  -- codex
public import EVIPaper.Found.E.HopfLaxStaticContact  -- codex
public import EVIPaper.Found.E.HopfLaxContactGradient  -- codex
public import EVIPaper.Found.E.HopfLaxCutoffProfiles  -- codex
public import EVIPaper.Found.E.HopfLaxCutoffGradient  -- codex
public import EVIPaper.Found.E.HopfLaxContactSharpness  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicMaps  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicStatic  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicTime  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicSpatial  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicEarlier  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicReflection  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicLater  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicOrdered  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicComposition  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicFlow  -- codex
public import EVIPaper.Found.E.HopfLaxCutoffCharacteristic  -- codex
public import EVIPaper.Found.E.HopfLaxContactDifferential  -- codex
public import EVIPaper.Found.E.HopfLaxContactSymmetry  -- codex
public import EVIPaper.Found.E.HopfLaxContactMeasurable  -- codex
public import EVIPaper.Found.E.HopfLaxJacobianOperator  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicDifferential  -- codex
public import EVIPaper.Found.E.HopfLaxJacobianTime  -- codex
public import EVIPaper.Found.E.HopfLaxJacobianPositive  -- codex
public import EVIPaper.Found.E.HopfLaxJacobianExpansion  -- codex
public import EVIPaper.Found.E.HopfLaxRationalDifferentiability  -- codex
public import EVIPaper.Found.E.HopfLaxGrowthAcceleration  -- codex
public import EVIPaper.Found.E.HopfLaxJacobianAcceleration  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicRho  -- codex
public import EVIPaper.Found.E.HopfLaxCharacteristicCurvature  -- codex
public import EVIPaper.Found.E.HopfLaxScalarConvexity  -- codex
public import EVIPaper.Found.E.Truncation
public import EVIPaper.Found.R.EnergyMinorant
public import EVIPaper.Found.R.EnergyNegative
public import EVIPaper.Found.R.PotentialEnergy  -- codex
public import EVIPaper.Found.R.EnergyShift
public import EVIPaper.Found.R.EnergyDomination
public import EVIPaper.Inst.Sec2.Truncation
-- codex: recovery along measurable exhaustions and the real-radius version of prelim:trunc.
public import EVIPaper.Found.E.TruncationRecovery
public import EVIPaper.Found.R.EnergyRecovery
public import EVIPaper.Inst.Sec2.TruncationRecovery
public import EVIPaper.Found.M.ProbabilityRestriction
public import EVIPaper.Found.R.EnergyIncrement
public import EVIPaper.Found.R.EnergyUpper
public import EVIPaper.Inst.Sec2.NormalizedEnergy
-- codex: signed variation of finite measures and the Section 7 energy comparison.
public import EVIPaper.Found.M.MeasureVariation
public import EVIPaper.Found.R.EnergyVariation
public import EVIPaper.Inst.Sec7.EnergyComparison
public import EVIPaper.Inst.Sec7.SharpFarCut
-- codex: two-radius scaling for the concrete cone distance and its minimizing plans.
public import EVIPaper.Found.Defs.HKScaling
public import EVIPaper.Found.G.TwoRadiusCost
public import EVIPaper.Found.M.ScaledPlans
public import EVIPaper.Found.E.Scaling
-- codex: separation by bounded Lipschitz tests and the actual finite-measure HK metric.
public import EVIPaper.Found.Defs.LinearConeTest
public import EVIPaper.Found.G.ConeTestBounds
public import EVIPaper.Found.M.ConeTestIntegrals
public import EVIPaper.Found.M.TargetCut
public import EVIPaper.Found.E.FarCut
-- codex. Optimal cone-plan restrictions in Lemma 2.22.
public import EVIPaper.Found.E.PlanSplitting
public import EVIPaper.Found.E.AngularCutoff
public import EVIPaper.Found.E.LETConcentration
public import EVIPaper.Found.E.LETScaling  -- codex
public import EVIPaper.Found.E.LETRadial   -- codex
public import EVIPaper.Found.E.LETFarTarget  -- codex
public import EVIPaper.Found.E.LETTargetVariation  -- codex
public import EVIPaper.Found.E.LETUnusedSource
public import EVIPaper.Found.E.LETSelectedSplit  -- codex
public import EVIPaper.Found.E.LETWeightedPlan  -- codex
public import EVIPaper.Found.E.LETFromCone  -- codex
public import EVIPaper.Found.E.LETInverseDensity  -- codex
public import EVIPaper.Found.E.LETToCone  -- codex
public import EVIPaper.Found.E.LETValue  -- codex
public import EVIPaper.Found.E.LETLiftSplit  -- codex
public import EVIPaper.Found.E.LETActiveNormalization  -- codex
public import EVIPaper.Found.E.LETConeDilation  -- codex
public import EVIPaper.Found.E.LETRelaxedCosine  -- codex
public import EVIPaper.Found.E.LETOptimizerGraph  -- codex
public import EVIPaper.Found.E.StrictAngularCutoff  -- codex
public import EVIPaper.Found.E.ConeCoordinates  -- codex
public import EVIPaper.Found.E.RelaxedCompletion  -- codex
public import EVIPaper.Found.E.RelaxedCoordinates  -- codex
public import EVIPaper.Found.E.ProbabilityNormalization  -- codex
public import EVIPaper.Found.E.ConeAttainment  -- codex
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.E.NarrowContinuity
public import EVIPaper.Found.Defs.Subdomain
public import EVIPaper.Found.M.Subdomain
public import EVIPaper.Found.M.ConvexSupport
public import EVIPaper.Found.E.Subdomain
-- codex: intrinsic subdomain energies and transport of the EVI observer set.
public import EVIPaper.Found.R.SubdomainEnergy
public import EVIPaper.Sec2.IsometricEVI
public import EVIPaper.Inst.Sec2.HKMeasure
public import EVIPaper.Inst.Sec2.OptimalTransportGrowth -- codex, Lemma 2.7(iii)
public import EVIPaper.Found.M.ContinuityPartition  -- codex
public import EVIPaper.Found.E.AtomicApproximation  -- codex
public import EVIPaper.Found.E.TransportGrowth  -- codex
public import EVIPaper.Found.E.NarrowApproximation  -- codex
public import EVIPaper.Found.E.Completeness  -- codex
-- codex: the probability sphere, its metric cone, and guarded radial growth of the energy.
public import EVIPaper.Found.M.ProbabilityMass
public import EVIPaper.Inst.Sec3.RadialEnergy
public import EVIPaper.Found.G.GeodesicCriterion  -- codex
public import EVIPaper.Found.E.ReactionGeodesic  -- codex
public import EVIPaper.Found.E.OptimalTriple  -- codex
public import EVIPaper.Found.E.ReactionUniqueness  -- codex
public import EVIPaper.Inst.Sec3.ReactionGeodesic  -- codex
public import EVIPaper.Found.M.SeparatedBlocks  -- codex
public import EVIPaper.Found.M.NormalizedBlock
public import EVIPaper.Found.R.BlockEnergy  -- codex
public import EVIPaper.Sec3.ReactionProfile  -- codex
public import EVIPaper.Sec3.ReactionObstruction  -- codex
public import EVIPaper.Sec3.ReactionExpansions  -- codex
public import EVIPaper.Inst.Sec4.ReactionEnergy  -- codex
public import EVIPaper.Found.M.AffineMinorants  -- codex, proofs by claude
public import EVIPaper.Found.M.EnergyCutoffs
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Inst.Sec8.PowerEnergy -- codex, checkpoint 4au

-- codex. Borel dual attainment and optimal LET marginals (R1.1).
public import EVIPaper.Found.E.LETBorelOptimality
public import EVIPaper.Found.E.LETConullProduct
public import EVIPaper.Found.E.LETDensitySufficiency
public import EVIPaper.Found.E.LETDualUniqueness
public import EVIPaper.Found.E.LETFarSupport
public import EVIPaper.Found.E.LETOptimalDensities
public import EVIPaper.Found.E.LETOptimalPotentials
public import EVIPaper.Found.E.LETOptimalResidual
public import EVIPaper.Found.E.LETOptimalityCriterion
public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.E.LETRectangleVariation
public import EVIPaper.Found.R.DualFactorContact

-- codex. Tight optimal potentials and their contact sets (R1.2).
public import EVIPaper.Found.G.LETLogTransforms
public import EVIPaper.Found.G.LETLogContact
public import EVIPaper.Found.R.LETLogTransformFactors
public import EVIPaper.Found.E.LETTightFactors
public import EVIPaper.Found.E.LETTightDomains
public import EVIPaper.Found.E.LETTightOptimality
public import EVIPaper.Found.E.LETTightContact
public import EVIPaper.Found.E.LETTightHopfLax

-- codex. The first-order Monge problem for finite HK endpoints (R2.2).
public import EVIPaper.Found.G.LETMongeGeometry
public import EVIPaper.Found.E.LETMongeActive
public import EVIPaper.Found.E.LETMongeCoordinates
public import EVIPaper.Found.E.LETMongeGraph
public import EVIPaper.Found.E.LETMongeExistence
public import EVIPaper.Found.E.LETMongeUniqueness
public import EVIPaper.Found.E.LETMongeProblem
public import EVIPaper.Found.E.LETMongeOptimality
public import EVIPaper.Found.E.LETCompactMonge
public import EVIPaper.Found.E.LETMongeSubdomain

-- codex. Dual attainment and contact on every given HK geodesic (R3.1).
public import EVIPaper.Found.E.HopfLaxMeasureDuality
public import EVIPaper.Found.E.HopfLaxDualTimeSteps
public import EVIPaper.Found.E.HopfLaxMeasureProfiles
public import EVIPaper.Found.E.HopfLaxGeodesicAdmissibility
public import EVIPaper.Found.E.HopfLaxGeodesicValues
public import EVIPaper.Found.E.HopfLaxGeodesicDuality

-- codex. LMS23 Theorem 5.2, characteristic Monge transport on a given geodesic (R3.2).
public import EVIPaper.Found.R.HopfLaxMongeLog
public import EVIPaper.Found.E.HopfLaxMongeTime
public import EVIPaper.Found.E.HopfLaxMongeDual
public import EVIPaper.Found.E.HopfLaxMongeSolution
public import EVIPaper.Found.E.HopfLaxMongeDiagonal
public import EVIPaper.Found.E.HopfLaxMongeRegular
public import EVIPaper.Found.E.HopfLaxMongeSubinterval
public import EVIPaper.Found.E.HopfLaxMongeBorel
public import EVIPaper.Found.E.HopfLaxGeodesicMonge

-- codex. LMS23 Theorem 5.4, geodesics from measures on an interior contact set (R3.3).
public import EVIPaper.Found.G.GeodesicEnergyExtension
public import EVIPaper.Found.E.HopfLaxRestrictionMeasure
public import EVIPaper.Found.E.HopfLaxRestrictionCost
public import EVIPaper.Found.E.HopfLaxRestrictionDual
public import EVIPaper.Found.E.HopfLaxRestrictionGeodesic

-- codex. Physical cone chords and the two-time plan of a given HK geodesic.
public import EVIPaper.Found.E.HopfLaxCharacteristicSegment
public import EVIPaper.Found.E.HopfLaxCharacteristicChord
public import EVIPaper.Found.E.HopfLaxCharacteristicRotation
public import EVIPaper.Found.E.HopfLaxPhysicalCharacteristic
public import EVIPaper.Found.E.HopfLaxCharacteristicPlan

-- codex. Exact inactive marginals, zero residuals and characteristic displacements.
public import EVIPaper.Found.M.HomogeneousRestriction
public import EVIPaper.Found.E.LETOptimalConeBalance
public import EVIPaper.Found.E.LETOptimalConeResidual
public import EVIPaper.Found.E.LETOptimalConeDisplacement
public import EVIPaper.Found.E.HopfLaxCharacteristicEndpoints
public import EVIPaper.Found.E.HopfLaxCharacteristicResidual
-- codex. A common Borel set confines the entire physical lift to the endpoint subcone.
public import EVIPaper.Found.E.HopfLaxCharacteristicConfinement

-- codex. Densities along an HK geodesic and the endpoint area formula (R3.4).
public import EVIPaper.Found.M.DensityTransportNull
public import EVIPaper.Found.M.InjectiveDensityTransport
public import EVIPaper.Found.M.BorelBiLipschitzPartition
public import EVIPaper.Found.M.AreaDensity
public import EVIPaper.Found.E.HopfLaxDensityPropagation
public import EVIPaper.Found.E.HopfLaxCreationResidual
public import EVIPaper.Found.E.HopfLaxInteriorDensityGeometry
public import EVIPaper.Found.E.HopfLaxInteriorDensity
public import EVIPaper.Found.E.HopfLaxStaticDensity
public import EVIPaper.Found.E.HopfLaxStaticDensityLaw
public import EVIPaper.Found.E.HopfLaxTransportedDensityLimit
public import EVIPaper.Found.E.HopfLaxCriticalDensity
public import EVIPaper.Found.E.HopfLaxEndpointDensityGeometry
public import EVIPaper.Found.E.HopfLaxEndpointDensity
public import EVIPaper.Found.E.HopfLaxGeodesicEndpointDensity
public import EVIPaper.Found.M.HKLebesgueParts
public import EVIPaper.Found.E.HopfLaxAbsoluteTransport
public import EVIPaper.Found.E.HopfLaxSingularTransport
public import EVIPaper.Found.E.HopfLaxGeodesicSplitting

-- codex. LMS sufficiency for the relaxed internal energy along every given HK geodesic.
public import EVIPaper.Found.R.ConvexEndpointBounds
public import EVIPaper.Found.M.HKSpecificEnergy
public import EVIPaper.Found.M.HKSpecificEnergyIntegral
public import EVIPaper.Found.E.HKRayEnergy
public import EVIPaper.Found.E.HKSingularEnergy
public import EVIPaper.Found.E.HopfLaxEnergyEndpointGeometry
public import EVIPaper.Found.E.HopfLaxEnergyEndpoint
public import EVIPaper.Found.E.HopfLaxEnergyChord
public import EVIPaper.Found.E.HopfLaxEnergyGrowth
public import EVIPaper.Found.E.HopfLaxEnergyAcBound
public import EVIPaper.Found.E.HopfLaxSpecificEnergyBound
public import EVIPaper.Found.E.HKGeodesicEnergy
public import EVIPaper.Inst.Sec2.LMSSufficiency
-- codex. Applications of LMS sufficiency to concrete internal energies.
public import EVIPaper.Inst.Sec4.InternalEnergy
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
-- codex. One-step minimisers on compact HK and SHK measure spaces.
public import EVIPaper.Inst.Sec5.CompactMinimisers
public import EVIPaper.Inst.Sec5.AffineHKStep
-- codex. Absolute continuity and the no-uphill inequality for actual HK and SHK steps.
public import EVIPaper.Found.E.SingularTargetCompetitor
public import EVIPaper.Found.E.ApexTargetCompetitor
public import EVIPaper.Found.E.NoUphillPlan
public import EVIPaper.Found.E.UphillBands
public import EVIPaper.Found.E.NoUphillRepresentatives
public import EVIPaper.Found.R.DensityBandVariation
public import EVIPaper.Inst.Sec5.NoUphill
-- codex. Actual one-step and iterated HK density bounds in Proposition 5.5.
public import EVIPaper.Found.E.DensityBoundBands
public import EVIPaper.Found.E.DensityBoundSplice
public import EVIPaper.Found.E.BalancedDensitySplice
public import EVIPaper.Found.R.DensityBoundEnergy
public import EVIPaper.Found.R.ProfileTargetVariation
public import EVIPaper.Found.R.ChemicalPotentialLevels  -- codex
public import EVIPaper.Found.E.ProfileMarginalComparison  -- codex
public import EVIPaper.Found.E.LETUpperMarginal  -- codex
public import EVIPaper.Inst.Sec5.ProfileSingularTarget  -- codex
public import EVIPaper.Inst.Sec5.ProfileOccupiedTarget  -- codex
public import EVIPaper.Inst.Sec5.ProfileVacantTarget  -- codex
public import EVIPaper.Inst.Sec6.CompactHKProfile  -- codex
public import EVIPaper.Inst.Sec6.CompactHKUpperSource  -- codex
public import EVIPaper.Inst.Sec7.CompactHKPressure  -- codex
public import EVIPaper.Sec5.HKDensityStep
public import EVIPaper.Sec5.ProbabilityDensityBands
public import EVIPaper.Sec5.HKDensityIteration
public import EVIPaper.Sec5.HKSourceInsertion
public import EVIPaper.Sec5.SHKDensityStep
-- codex. Variational regularisation for the recovery lemma.
public import EVIPaper.Found.R.BoundedDensityEnergy
public import EVIPaper.Sec5.ResolventRecovery
public import EVIPaper.Sec5.HKResolventExistence
-- codex. Cell approximation, finite-slope recovery and density of the energy domains.
public import EVIPaper.Found.M.CellPartition
public import EVIPaper.Found.M.PositiveMeshPartition
public import EVIPaper.Found.M.CellAverageConvergence
public import EVIPaper.Found.M.CellAverageL1
public import EVIPaper.Found.M.FiniteMeasureMix
public import EVIPaper.Found.R.CellAverageEnergy
public import EVIPaper.Found.R.PositiveDensityMix
public import EVIPaper.Found.R.CellPreparation
public import EVIPaper.Sec5.RecoveryDensityClass
public import EVIPaper.Sec5.RegularSetInvariance

public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.HKBallSemiconcavity
public import EVIPaper.Found.E.HopfLaxCharacteristicBallBounds
public import EVIPaper.Found.E.HopfLaxCharacteristicObserverGeometry
public import EVIPaper.Found.E.HopfLaxCharacteristicProjection
public import EVIPaper.Found.E.HopfLaxGeodesicBallMass
public import EVIPaper.Found.E.HopfLaxObserverMarginals
public import EVIPaper.Found.E.LETBallDensityBounds
public import EVIPaper.Found.E.LETBallDensityContact
public import EVIPaper.Found.E.LETBallDensityLower
public import EVIPaper.Found.E.LETUnitObserverPlan
public import EVIPaper.Found.G.GeodesicObserverConcavity
public import EVIPaper.Found.M.BallMassBounds
public import EVIPaper.Found.M.TransportGrowthBall
public import EVIPaper.Inst.Sec5.CompactBallCover
public import EVIPaper.Sec5.CompactBallDensityClass

-- codex, checkpoint 4cd. Spherical observer semiconcavity.
public import EVIPaper.Found.G.ObserverAngleComposition
public import EVIPaper.Found.G.ObserverAngleDerivatives
public import EVIPaper.Found.G.SphericalObserverTransfer
public import EVIPaper.Found.G.UnitChordCorrection
public import EVIPaper.Found.G.UnitChordCover
public import EVIPaper.Found.G.UnitChordObserverProfile
public import EVIPaper.Found.G.UnitChordParameters
public import EVIPaper.Found.G.UnitChordPerspective
public import EVIPaper.Found.G.UnitChordRadialDerivatives
public import EVIPaper.Found.G.UnitChordRay
public import EVIPaper.Sec5.SphericalDensityClass

-- codex, 4ce. Local angles, finite common lifts and the actual HK Gram inequality.
public import EVIPaper.Found.E.CommonSourceGeodesics
public import EVIPaper.Found.E.CommonSourceLift
public import EVIPaper.Found.E.HKAngleGram
public import EVIPaper.Found.E.HKAngleIntegration
public import EVIPaper.Found.E.HKLocalAngles
public import EVIPaper.Found.G.ApexAngles
public import EVIPaper.Found.G.ComparisonAngles
public import EVIPaper.Found.G.ConeTangent
public import EVIPaper.Found.G.ConeTangentChord
public import EVIPaper.Found.G.GramAngleScalar
public import EVIPaper.Found.G.GramAngles
public import EVIPaper.Found.G.IntegratedGramAngles
public import EVIPaper.Found.G.PhysicalBallCone
public import EVIPaper.Found.G.SingleActiveAngles
public import EVIPaper.Found.G.SphereAngleChord
public import EVIPaper.Found.G.SphereAngleComparison
public import EVIPaper.Found.G.SphereAngleGram
public import EVIPaper.Found.G.SphereAngleLimit
public import EVIPaper.Found.G.SphereAnglePhysical
public import EVIPaper.Found.G.SphereAnglePhysicalLocal
public import EVIPaper.Found.M.CommonSourceGluing
public import EVIPaper.Inst.Sec5.HKAngles

-- codex, 4cf. Shared Section 2 and Section 5 proofs for the compact flow assembly.
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec5.CompactMeasureGeometry
public import EVIPaper.Sec5.CompactMeasureRegularity
public import EVIPaper.Inst.Sec5.ActualCompactFlow
public import EVIPaper.Inst.Sec5.NegativePowerZeroDatum

-- codex, 4cg. Finite-energy minimizing movements on compact HK and SHK.
public import EVIPaper.Sec2.MMInterpolation
public import EVIPaper.Sec2.MS.FiniteEnergyConstant
public import EVIPaper.Sec2.MS.QuarterRate
public import EVIPaper.Sec2.MS.FiniteEnergyGeodesic
public import EVIPaper.Sec5.CompactMeasureMinimisers
public import EVIPaper.Sec5.FiniteEnergyError
public import EVIPaper.Sec5.SublevelDecay
public import EVIPaper.Sec5.LaM22Normalization
public import EVIPaper.Sec5.LaM22SmallComponent
public import EVIPaper.Sec5.LaM22TestMeasures
public import EVIPaper.Sec5.LaM22BlockOptimality
public import EVIPaper.Sec5.LaM22MidpointSupport
public import EVIPaper.Sec5.FiniteEnergyInterface
public import EVIPaper.Sec5.FiniteEnergyUpTo

-- codex, 4ch. HK geodesics from Borel cone interpolation.
public import EVIPaper.Found.G.ClippedConvexSegment
public import EVIPaper.Found.E.ShortConeGeodesic
public import EVIPaper.Found.E.AllAngleConeGeodesic
public import EVIPaper.Found.E.OrdinaryLiftShortSupport
public import EVIPaper.Found.E.ConePathGeodesic
public import EVIPaper.Found.E.HKGeodesicExistence
public import EVIPaper.Inst.Sec2.HKMetricFacts

public import EVIPaper.Sec2.MS.DiniEnergyApproximation
public import EVIPaper.Sec2.MS.DiniMinorant
public import EVIPaper.Sec2.MS.DiniIntegralLimit
public import EVIPaper.Sec2.MS.DiniExtendedObservers
public import EVIPaper.Sec2.MS.DiniToIntegral

-- codex, 4cj. Restricted half-angle plans and the one-step HK growth estimate.
public import EVIPaper.Found.E.TargetRadiusCompetitor
public import EVIPaper.Inst.Sec6.PlanGrowth
public import EVIPaper.Inst.Sec7.PlanGrowthNormalization

-- codex, 4ck. Spherical growth on actual plans and the exact one-step cutoff.
public import EVIPaper.Found.E.MongeGrowth
public import EVIPaper.Found.E.GraphTargetVariation
public import EVIPaper.Sec6.PlanLipschitzStep
public import EVIPaper.Sec6.DirectMinimiser
public import EVIPaper.Inst.Sec6.ProperMinimiser
public import EVIPaper.Sec7.BoundedGrowthEnergy
public import EVIPaper.Sec7.PlanGrowthVariation

-- codex. Subdomain flows and the regularity of sublevel EVI solutions.
public import EVIPaper.Sec6.IsometricFlow
public import EVIPaper.Sec8.IsometricSublevel
public import EVIPaper.Inst.Sec6.SubdomainFlow
public import EVIPaper.Sec8.MetricSpeed
public import EVIPaper.Sec8.SublevelIncrementIntegral
public import EVIPaper.Sec8.SublevelIncrement
public import EVIPaper.Sec8.SublevelAction
public import EVIPaper.Sec8.SublevelRegularity
public import EVIPaper.Sec8.RegularityApplications
public import EVIPaper.Found.M.RadialTailCutoff
public import EVIPaper.Sec5.FiniteEnergyNodeLimit
public import EVIPaper.Sec6.MeasurePlanGrowth
public import EVIPaper.Sec6.HKSchemeTightness
public import EVIPaper.Sec6.CompactHKTightness
public import EVIPaper.Sec6.HKMeasureExhaustion
public import EVIPaper.Inst.Sec6.ConvexHKTightFlow
public import EVIPaper.Inst.Sec6.LaM22OriginalCompact

-- codex. Spherical geodesics and unbounded EVI flows on actual measures.
public import EVIPaper.Found.G.ConeBaseGeodesic
public import EVIPaper.Sec2.SphericalGeodesics
public import EVIPaper.Sec2.ZeroDimensionalConvexity
public import EVIPaper.Sec2.NormalizedMeasureEnergy
public import EVIPaper.Sec6.NestedHKDomains
public import EVIPaper.Sec7.MeasurePlanGrowthNormalization
public import EVIPaper.Sec7.SHKSchemeTightness
public import EVIPaper.Sec7.CompactSHKTightness
public import EVIPaper.Sec7.SHKMeasureExhaustion
public import EVIPaper.Sec7.NestedSHKDomains
public import EVIPaper.Inst.Sec7.ConvexSHKTightFlow

-- codex. Exact schemes and the compact and unbounded power flows.
public import EVIPaper.Sec5.CompactSHKInterface
public import EVIPaper.Sec5.SHKDensityHorizon
public import EVIPaper.Sec5.CompactHKInterface
public import EVIPaper.Sec5.PreparedMMSchemes
public import EVIPaper.Sec8.SublevelSchemeNodeLimit
public import EVIPaper.Sec8.SublevelComparisonBound
public import EVIPaper.Inst.Sec8.EuclideanMMSchemes

-- codex, 4cs. Positive-time continuity and finite energy from the integrated EVI.
public import EVIPaper.Sec2.MS.IntegralContinuity

-- codex, 4ct. The cone and SHK geodesic correspondence for arbitrary positive endpoint radii.
public import EVIPaper.Found.G.ConeAngularProjection
public import EVIPaper.Found.G.PositiveChord
public import EVIPaper.Found.G.ConeGeodesicCorrespondence
public import EVIPaper.Sec2.PositiveSphericalGeodesics

-- codex, 4cx. Lemma 3.4 for finite measures in affine time.
public import EVIPaper.Inst.Sec3.UniqueMeasureGeodesic

-- codex, 4cy. Radial profiles and midpoint geometry for Theorem 3.16.
public import EVIPaper.Found.E.OptimalMidpointTriple
public import EVIPaper.Found.G.RadialContact
public import EVIPaper.Found.G.EuclideanConeMidpoint
public import EVIPaper.Sec3.MidpointDilution
public import EVIPaper.Sec3.RigidityMidpointChord
public import EVIPaper.Sec4.RigidityProfile

-- codex, 4cz. Appendix B, Proposition B.5 on finite Borel measures.
public import EVIPaper.Found.G.QuadraticTestMap
public import EVIPaper.Found.G.QuadraticTestUniform
public import EVIPaper.Found.G.QuadraticTestChart
public import EVIPaper.Found.G.QuadraticTestContact
public import EVIPaper.Found.M.CalibratedGraphDensity
public import EVIPaper.Found.M.QuadraticTestSlice
public import EVIPaper.Found.E.CalibratedGraphOptimality
public import EVIPaper.Found.E.CalibratedGraphMidpoint
public import EVIPaper.Found.E.QuadraticGraphOptimality
public import EVIPaper.Found.E.QuadraticGraphMidpoint
public import EVIPaper.Found.E.QuadraticGraphGeodesic
public import EVIPaper.Found.E.QuadraticGraphRealization
public import EVIPaper.Found.E.QuadraticTestMeasures
public import EVIPaper.Found.E.QuadraticCenterTest

-- codex, 4dc. Appendix C and the weak converse of the LMS criterion.
public import EVIPaper.Sec4.IsotropicProfile
public import EVIPaper.Found.E.QuadraticShear
public import EVIPaper.Sec4.IsotropicNecessity
public import EVIPaper.Found.E.InteriorDensityEnergy
public import EVIPaper.Inst.Sec4.LMSNecessity

-- codex, 4dd. The local SHK necessity theorem on actual probability measures.
public import EVIPaper.Found.E.InteriorReservoir
public import EVIPaper.Found.E.QuadraticIsotropicCost
public import EVIPaper.Found.E.QuadraticShortSeparation
public import EVIPaper.Found.E.SphericalTestEnergy
public import EVIPaper.Found.E.SphericalTestLimits
public import EVIPaper.Found.R.SphericalReservoirLimit
public import EVIPaper.Sec3.SphericalCenterTransfer
public import EVIPaper.Sec3.SphericalConvexityScalar
public import EVIPaper.Sec3.SphericalReservoirChord
public import EVIPaper.Inst.Sec3.SphericalNecessity

-- codex, D2–D3. Pressure tests and positive-time extension of the compact power flow.
public import EVIPaper.Sec8.PressureVariation
public import EVIPaper.Sec8.PowerExtension
public import EVIPaper.Sec8.LinearSublevelExtension -- codex, checkpoint 4df
public import EVIPaper.Sec8.PowerDissipation
public import EVIPaper.Sec8.PressureSobolev
public import EVIPaper.Sec8.ClosedDomainSobolev
public import EVIPaper.Sec8.InteriorMollification
public import EVIPaper.Sec8.InteriorSobolevLimit
public import EVIPaper.Sec8.ConvexBodyPoincare
public import EVIPaper.Sec8.EuclideanDomainSobolev
public import EVIPaper.Sec8.ConvexBodySobolev
public import EVIPaper.Sec8.PowerDissipationSharp  -- codex, D2–D3 (4.7)
public import EVIPaper.Sec8.PowerSmoothingBounds  -- codex, D2–D3 (4.5)–(4.10)
public import EVIPaper.Sec8.PressureJacobian
public import EVIPaper.Sec8.PressureGradient
public import EVIPaper.Sec8.PressureL2 -- codex, checkpoint 4dy
public import EVIPaper.Sec8.SublevelSlopeSpeed -- codex, checkpoint 4dy

-- Outlook results of antigravity, integrated by codex.
public import EVIPaper.Sec4.HighDimension.Shifted
public import EVIPaper.Sec4.HighDimension.Duality
public import EVIPaper.Sec4.HighDimension.Mixtures
public import EVIPaper.Sec4.HighDimension.ExtremeRay
public import EVIPaper.Sec4.HighDimension.AdditiveExtremeRay
public import EVIPaper.Sec4.WeightedCriterion
public import EVIPaper.Inst.Sec6.InfiniteVolumeObstruction
public import EVIPaper.Inst.Sec8.WeightedPowerEstimates

-- E6 Lemma 3.1 and Corollary 1.2. Proofs by antigravity, integrated by codex.
public import EVIPaper.Sec4.ConfinedPowerCoercivity
public import EVIPaper.Found.R.ConeHessianPotential
public import EVIPaper.Found.G.PhysicalConePotential
public import EVIPaper.Inst.Sec4.ConfinedNegativePower
public import EVIPaper.Inst.Sec6.ConfinedPotentialObstruction

-- E6 Theorem 4.1. Proofs by antigravity, integrated by codex.
public import EVIPaper.Found.R.ThreeBallMidpointLimit
public import EVIPaper.Sec2.ThreeBlockMidpoint
public import EVIPaper.Inst.Sec7.SHKPotentialObstruction

-- Confined HK topology and JKO attainment. Proofs by antigravity, integrated by codex.
public import EVIPaper.Inst.Sec5.ConfinedEnergyTopology
public import EVIPaper.Inst.Sec6.ConfinedResolvent

-- E6 Lemma 3.1 on closed balls. Proofs by antigravity, integrated by codex.
public import EVIPaper.Inst.Sec5.ConfinedSubdomain

-- Confined SHK sublevels and extension. Proofs by antigravity, integrated by codex.
public import EVIPaper.Found.E.ClosedBallAuxiliaryUpperCap -- codex, E6 closed-ball density bound (4fc)
public import EVIPaper.Inst.Sec7.ConfinedCompactHKFlow
public import EVIPaper.Inst.Sec7.ConfinedExhaustionBounds
public import EVIPaper.Inst.Sec7.ConfinedSHKTopology
public import EVIPaper.Inst.Sec8.ConfinedSHKSublevel
-- codex, 4ev. Weighted negative-power flows on the real line.
public import EVIPaper.Found.E.WeightedLineCharacteristic
public import EVIPaper.Inst.Sec7.WeightedLineConvexity
public import EVIPaper.Inst.Sec8.WeightedLineFlows
public import EVIPaper.Inst.Sec8.ConfinedHKExhaustion

-- codex, 4ex. Distributional weights and one-step spherical density bounds.
import EVIPaper.Found.E.DistributionalLineWeight
import EVIPaper.Found.R.PowerStepAngles
import EVIPaper.Inst.Sec7.NegativePowerSphericalStep

-- codex. Power divergences, concentration, and equilibrium estimates.
public import EVIPaper.Sec3.PowerDivergence
public import EVIPaper.Sec3.PowerConcentration
public import EVIPaper.Inst.Sec4.PowerDivergence
public import EVIPaper.Sec8.PowerVariance
public import EVIPaper.Sec8.EquilibriumDecay
public import EVIPaper.Inst.Sec8.PowerEquilibrium

-- codex. Positive-power equilibrium and nonlinear pressure estimates.
public import EVIPaper.Found.E.HellingerBound
public import EVIPaper.Sec8.PowerEquilibrium
public import EVIPaper.Sec8.PowerPressureInverse
public import EVIPaper.Sec8.PowerPressureMollification
public import EVIPaper.Sec8.PowerPressureVariance
public import EVIPaper.Sec8.PowerEquilibriumRate

/-!
# Sectioned Lean development for the paper in `papers/convex-energies-and-evi-flows-in-hellinger-kantorovich-geometry/`

See `BLUEPRINT.md` for the rules.
Foundation migration by codex: see the import matrix in `BLUEPRINT.md`;
`tools/check_layers.py` enforces it, including absence of dependency cycles.
-/
