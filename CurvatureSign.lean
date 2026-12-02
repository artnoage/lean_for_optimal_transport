module

/- Part of the formalisation of the CurvatureSign project: the root module, importing the whole
   library.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

-- General parts (namespace `CurvatureSign.Flows`)
public import CurvatureSign.Flows.DiscreteEVI
public import CurvatureSign.Flows.Endpoint
public import CurvatureSign.Flows.TwoGrid
public import CurvatureSign.Flows.Limit
public import CurvatureSign.Flows.LocalUpTo
public import CurvatureSign.Flows.LocalShortening
public import CurvatureSign.Flows.LocalLimit
public import CurvatureSign.Flows.Local
public import CurvatureSign.Flows.LocalUpToGlobal
-- The metric core
public import CurvatureSign.Metric.Split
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
