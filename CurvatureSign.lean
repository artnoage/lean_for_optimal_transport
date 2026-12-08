module

/- Part of the formalisation of the CurvatureSign project: the root module, importing the whole
   library.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

-- The metric core
public import CurvatureSign.Metric.Split
public import CurvatureSign.Metric.NearlyStraightGrid
public import CurvatureSign.Metric.StepCredits
public import CurvatureSign.Metric.NodeSum
public import CurvatureSign.Metric.PatchErrors
public import CurvatureSign.Metric.PatchBounds
public import CurvatureSign.Metric.Patch
public import CurvatureSign.Metric.Main
public import CurvatureSign.Metric.SchemeRate
-- Other parts
public import CurvatureSign.Curve.Comparison
public import CurvatureSign.Curve.NodeSum
public import CurvatureSign.Curve.Patch
public import CurvatureSign.Curve.Global
public import CurvatureSign.Rates.LengthBudget
public import CurvatureSign.Rates.ProductBudget
public import CurvatureSign.Trees.ODC
public import CurvatureSign.HK.QuadraticGrowth
public import CurvatureSign.HK.CompactQuadraticGrowth
public import CurvatureSign.Rates.RateM
public import CurvatureSign.Rates.RateUnit
public import CurvatureSign.Rates.Blend
public import CurvatureSign.GraphCones.ArclengthSplit
public import CurvatureSign.GraphCones.ThetaTaylor
public import CurvatureSign.GraphCones.ThetaConvexity
public import CurvatureSign.GraphCones.ThetaArms
public import CurvatureSign.GraphCones.TaylorCycleCone
-- codex, the pure theta arrival test and the energy on the triangular cycle.
public import CurvatureSign.GraphCones.ThetaArrivalTest
public import CurvatureSign.GraphCones.TwoPageEnergy
-- codex, the two pure tests with one observer on the theta cone.
public import CurvatureSign.GraphCones.ThetaDepartureTest
-- codex, the fourth-vertex extension on the full tetrahedral cone.
public import CurvatureSign.GraphCones.TaylorConvexity
-- codex, named Taylor minimizers and the full-cone arrival obstruction.
public import CurvatureSign.GraphCones.TaylorArrivalTest
-- codex, the full Taylor departure step and all clauses of the graph-cone theorem.
public import CurvatureSign.GraphCones.GraphTheorem
-- codex, radial and sublevel estimates for the first-order girth rate.
public import CurvatureSign.Rates.GirthSublevel
public import CurvatureSign.Rates.GirthDefect
public import CurvatureSign.Rates.GirthCut
public import CurvatureSign.Rates.GirthHull
public import CurvatureSign.Rates.GirthProjection
public import CurvatureSign.Rates.GirthJump
public import CurvatureSign.Rates.GirthRadialBlock
public import CurvatureSign.Rates.GirthSpeed
public import CurvatureSign.Rates.GirthGoodRun
public import CurvatureSign.Rates.GirthFirstOrder
public import CurvatureSign.Rates.GirthTaylor
public import CurvatureSign.Complexes.WassersteinCompact
public import CurvatureSign.Complexes.Observer
public import CurvatureSign.Complexes.TurnMidpoint
public import CurvatureSign.Complexes.GraphChart
public import CurvatureSign.Complexes.WassersteinGeodesic
public import CurvatureSign.Complexes.ChartRemainder
public import CurvatureSign.Complexes.ChartTransfer
public import CurvatureSign.Complexes.WeightedRemainder
public import CurvatureSign.Complexes.FiniteChartGeneration
public import CurvatureSign.Complexes.GraphChartConstruction
public import CurvatureSign.Complexes.SimplicialWasserstein
public import CurvatureSign.Complexes.IntrinsicStar
public import CurvatureSign.Complexes.SingletonGeneration
public import CurvatureSign.Complexes.SimplicialPolarCoordinates
public import CurvatureSign.Complexes.SimplicialConeChart
public import CurvatureSign.Complexes.SimplicialAngularComponent
public import CurvatureSign.Complexes.SimplicialComponentChart
public import CurvatureSign.Complexes.SimplicialBareEdge
public import CurvatureSign.Complexes.SimplicialTriangleAntipodes
public import CurvatureSign.Complexes.SimplicialLinkCompact
public import CurvatureSign.Complexes.SimplicialLinkGeodesic
public import CurvatureSign.Complexes.SimplicialFaceArc
public import CurvatureSign.Complexes.SimplicialTriangleSectors
public import CurvatureSign.Complexes.SimplicialSectorIncidence
public import CurvatureSign.Complexes.SimplicialLocalArclength
public import CurvatureSign.Complexes.SimplicialComponentGraph
public import CurvatureSign.Complexes.ParticleGluing
public import CurvatureSign.Complexes.ParticleAlignment
public import CurvatureSign.Complexes.ParticleConcatenation
public import CurvatureSign.Complexes.OptimalParticleSubpaths
public import CurvatureSign.Complexes.ParticleRepresentation
public import CurvatureSign.Complexes.ParticleQuotient
public import CurvatureSign.Complexes.ParticleFatou
public import CurvatureSign.Complexes.ParticleTurn
public import CurvatureSign.Complexes.WassersteinObserver
public import CurvatureSign.Complexes.WassersteinTransfer
public import CurvatureSign.Complexes.SimplicialWassersteinGeneration
public import CurvatureSign.Complexes.GraphBouquet
public import CurvatureSign.Complexes.LinkStem
public import CurvatureSign.Complexes.AngularGraphModel
public import CurvatureSign.Complexes.LocalComparisonPotential
public import CurvatureSign.Complexes.EmbeddedGraphChart
public import CurvatureSign.Complexes.SimplicialGeneration
public import CurvatureSign.HK.ObserverDensity
public import CurvatureSign.HK.ObserverRadius
public import CurvatureSign.HK.UnitObserver
public import CurvatureSign.HK.RadialCorrection
public import CurvatureSign.HK.ParticleMoments
public import CurvatureSign.HK.ParticleComparison
public import CurvatureSign.HK.AngularCosine
public import CurvatureSign.HK.PolarProjection
public import CurvatureSign.HK.PhysicalComparison
public import CurvatureSign.HK.ApexComparison
public import CurvatureSign.HK.MeasureComparison
public import CurvatureSign.HK.SubdomainComparison
public import CurvatureSign.HK.RadialVariation
public import CurvatureSign.HK.RadialAngle
public import CurvatureSign.HK.SubdomainPatches
public import CurvatureSign.Metric.ProperSteps
public import CurvatureSign.HK.ShortBaseGeneration
public import CurvatureSign.Metric.OneStepEuler
public import CurvatureSign.Normed.AffineResolvent
public import CurvatureSign.Normed.AffineGeodesics
public import CurvatureSign.Normed.PlanarRigidity
public import CurvatureSign.Normed.AffineDifferential
public import CurvatureSign.Normed.AffineEVI
public import CurvatureSign.Normed.ObserverPairing
public import CurvatureSign.Normed.AngleDeficit
public import CurvatureSign.Normed.FixedObserver
public import CurvatureSign.Normed.ExactAngleObstruction
public import CurvatureSign.Normed.NoSpatialSplit
public import CurvatureSign.Transport.CAT0Chords
public import CurvatureSign.Transport.QuadraticLaws
public import CurvatureSign.Transport.CommonBasePlan
public import CurvatureSign.Transport.CommonBaseCurve
public import CurvatureSign.Transport.CommonCost
public import CurvatureSign.Transport.CommonBaseComparison
public import CurvatureSign.Transport.ProductChords
public import CurvatureSign.Transport.ExtendedIntegral
public import CurvatureSign.Transport.IntegratedConvexity
public import CurvatureSign.Transport.ParticleEnergies
public import CurvatureSign.Transport.CommonBaseEnergies
public import CurvatureSign.Transport.PotentialInteractionData
public import CurvatureSign.Transport.PotentialInteractionComparison
public import CurvatureSign.Transport.EnergyLowerSemicontinuity
public import CurvatureSign.Transport.QuadraticLowerBound
public import CurvatureSign.Transport.GridRates
public import CurvatureSign.Transport.PotentialInteractionFlow
public import CurvatureSign.Transport.CouplingInterpolation
public import CurvatureSign.Transport.GeodesicRigidity
public import CurvatureSign.Transport.StrictRowMinima
public import CurvatureSign.Transport.FiniteMatching
public import CurvatureSign.Transport.SeparatedParticles
public import CurvatureSign.Transport.CollisionFreeConvexity
public import CurvatureSign.Transport.HyperbolicMotions
public import CurvatureSign.Transport.CollisionParameters
public import CurvatureSign.Transport.HyperbolicPerturbations
public import CurvatureSign.Transport.EmpiricalPerturbation
public import CurvatureSign.Transport.QuadraticQuantization
public import CurvatureSign.Transport.CouplingQuantization
public import CurvatureSign.Transport.FiniteCouplingLimit
public import CurvatureSign.Transport.HyperbolicGeneration
public import CurvatureSign.Transport.HyperbolicLines
public import CurvatureSign.Transport.HyperbolicRadialConvexity
public import CurvatureSign.Transport.HyperbolicVerticalComparison
public import CurvatureSign.Transport.HyperbolicCAT0
public import CurvatureSign.Transport.HyperbolicWasserstein
-- codex, ordinary-chord obstruction on hyperbolic Wasserstein space
public import CurvatureSign.Transport.HyperbolicRightTriangle
public import CurvatureSign.Transport.HyperbolicSwitchCost
public import CurvatureSign.Transport.SlopeJumpBudget
public import CurvatureSign.Transport.HyperbolicTrainProfile
public import CurvatureSign.Transport.HyperbolicTrainScales
public import CurvatureSign.Transport.FiniteLabelDuality
public import CurvatureSign.Transport.TrainLabelLaws
public import CurvatureSign.Transport.HyperbolicTrainLaws
public import CurvatureSign.Transport.HyperbolicTrainMatching
public import CurvatureSign.Transport.HyperbolicTrainObserver
public import CurvatureSign.Transport.HyperbolicTrainMoments
public import CurvatureSign.Transport.HyperbolicOrdinaryObstruction
-- codex (packaged & audited by antigravity), diffuse tetrahedral energy and continuum of minimizers
public import CurvatureSign.Transport.NonlinearPotentialClock
public import CurvatureSign.Transport.QuadraticParticleAlignment
public import CurvatureSign.Transport.MeanPotential
public import CurvatureSign.Transport.DisplacementMeanConvexity
public import CurvatureSign.Transport.MeanPotentialSteps
public import CurvatureSign.Transport.BoundedParticleLaws
public import CurvatureSign.Transport.DiffuseTaylorEnergy
public import CurvatureSign.Transport.DiffuseTaylorParticles
public import CurvatureSign.Transport.DiffuseTaylorLaws
-- antigravity, diffuse tetrahedral observer obstructions (p:diffuse)
public import CurvatureSign.Transport.DiffuseTaylorCoordinates
public import CurvatureSign.Transport.DiffuseTaylorObserver
public import CurvatureSign.Transport.DiffuseTaylorArrival
public import CurvatureSign.Transport.DiffuseTaylorDeparture
-- antigravity, diffuse tetrahedral full-space flow and O(√τ) rate (p:diffuse)
public import CurvatureSign.Transport.ProperWassersteinCompactness
public import CurvatureSign.Transport.DiffuseTaylorFlow
-- antigravity, no metric product neighborhood of the tetrahedral apex (s:tetra)
public import CurvatureSign.GraphCones.NoProductNeighborhood
-- antigravity, model tripod engine and apex-minimum joint comparison (s:link)
public import CurvatureSign.GraphCones.ModelTripod
public import CurvatureSign.GraphCones.ApexMinimumJoint
-- antigravity, the doubled square compact complex and contrasting energies (s:link)
public import CurvatureSign.GraphCones.DoubledSquareLink
public import CurvatureSign.GraphCones.DoubledSquare
-- antigravity, Tietze–Nakajima convexity and the acute diameter bound (s:link)
public import CurvatureSign.GraphCones.TietzeNakajima
public import CurvatureSign.GraphCones.AcuteDiameterJoint
-- antigravity: arrival families, d:arrival-family and t:arrival-generation
public import CurvatureSign.Metric.SpaceOnlyHybrid
-- antigravity: t:hyp-chain, no finite-chain comparison near Dirac masses of W₂(ℍ)
public import CurvatureSign.Transport.HyperbolicSlowModulusObstruction
-- antigravity: t:w2-arrival (1)–(3), curves glued over the anchor
public import CurvatureSign.Transport.SemiconvexBaseHybrid
-- claude: d:arrival-family as stated in the paper, bridge, r:arrival-relation(1),
-- r:arrival-trivial
public import CurvatureSign.Metric.ArrivalFamily
