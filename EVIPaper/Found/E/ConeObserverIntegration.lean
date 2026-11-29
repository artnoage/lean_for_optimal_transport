module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Basic
public import EVIPaper.Found.M.HomogeneousGluing
public import EVIPaper.Found.M.PlanMass
import Mathlib.Tactic

/-!
Author: codex. Integration of a three-time cone inequality on common labels.

Individual homogeneous marginals supply all comparison plans and their finite costs.
Only the endpoint pair and the middle-observer pair need to be optimal. No curvature
or geometric claim is assumed beyond the stated almost-everywhere label inequality.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory Set
open scoped ENNReal

variable {L X : Type*} [MeasurableSpace L] [MeasurableSpace X]

/-- Two individual homogeneous marginals make their common-label pair admissible. -/
theorem admissiblePlan_map_pair_of_homogeneousMarginals (β : FiniteMeasure L)
    {A B : L → PhysicalCone X} {μ ν : HKMeasure X}
    (hA : Measurable A) (hB : Measurable B)
    (hμ : homogeneousMarginal (β.toMeasure.map A) = μ.toFiniteMeasure.toMeasure)
    (hν : homogeneousMarginal (β.toMeasure.map B) = ν.toFiniteMeasure.toMeasure) :
    AdmissiblePlan μ ν (β.map (fun l ↦ (A l, B l))) := by
  constructor
  · change homogeneousMarginal ((β.toMeasure.map (fun l ↦ (A l, B l))).map Prod.fst) = _
    rw [Measure.map_map measurable_fst (hA.prodMk hB)]
    exact hμ
  · change homogeneousMarginal ((β.toMeasure.map (fun l ↦ (A l, B l))).map Prod.snd) = _
    rw [Measure.map_map measurable_snd (hA.prodMk hB)]
    exact hν

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- The squared physical distance is integrable for any admissible common-label pair. -/
theorem integrable_sq_dist_of_admissible_pair (β : FiniteMeasure L)
    {A B : L → PhysicalCone X} {μ ν : HKMeasure X}
    (hA : Measurable A) (hB : Measurable B)
    (hα : AdmissiblePlan μ ν (β.map (fun l ↦ (A l, B l)))) :
    Integrable (fun l ↦ dist (A l) (B l) ^ 2) β.toMeasure := by
  have hm : Measurable (fun l ↦ dist (A l) (B l) ^ 2) := by
    simpa only [PhysicalCone.dist_sq, Function.comp_def] using
      PhysicalCone.measurable_costSq.comp (hA.prodMk hB)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun l ↦ sq_nonneg (dist (A l) (B l)))).mp
  have hc := hα.cost_ne_top_of_dist
  rw [conePlanCost_map β (hA.prodMk hB)] at hc
  simpa only [PhysicalCone.cost_eq_ofReal_dist_sq] using hc

/-- Real expected squared distance equals the real conversion of the finite cone cost. -/
theorem integral_sq_dist_eq_conePlanCost_toReal (β : FiniteMeasure L)
    {A B : L → PhysicalCone X} {μ ν : HKMeasure X}
    (hA : Measurable A) (hB : Measurable B)
    (hα : AdmissiblePlan μ ν (β.map (fun l ↦ (A l, B l)))) :
    (∫ l, dist (A l) (B l) ^ 2 ∂β.toMeasure) =
      (conePlanCost (β.map (fun l ↦ (A l, B l)))).toReal := by
  have hi := integrable_sq_dist_of_admissible_pair β hA hB hα
  have he : ENNReal.ofReal (∫ l, dist (A l) (B l) ^ 2 ∂β.toMeasure) =
      conePlanCost (β.map (fun l ↦ (A l, B l))) := by
    rw [conePlanCost_map β (hA.prodMk hB)]
    simpa only [PhysicalCone.cost_eq_ofReal_dist_sq] using
      ofReal_integral_eq_lintegral_ofReal hi
        (Filter.Eventually.of_forall fun l ↦ sq_nonneg (dist (A l) (B l)))
  have hn : 0 ≤ ∫ l, dist (A l) (B l) ^ 2 ∂β.toMeasure :=
    integral_nonneg fun l ↦ sq_nonneg (dist (A l) (B l))
  simpa only [ENNReal.toReal_ofReal hn] using congrArg ENNReal.toReal he

/-- Every admissible pair gives an upper bound for squared HK distance by its expected cost. -/
theorem hkDistance_sq_le_integral_sq_dist (β : FiniteMeasure L)
    {A B : L → PhysicalCone X} {μ ν : HKMeasure X}
    (hA : Measurable A) (hB : Measurable B)
    (hα : AdmissiblePlan μ ν (β.map (fun l ↦ (A l, B l)))) :
    hkDistance μ ν ^ 2 ≤ ∫ l, dist (A l) (B l) ^ 2 ∂β.toMeasure := by
  rw [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg,
    integral_sq_dist_eq_conePlanCost_toReal β hA hB hα]
  exact ENNReal.toReal_mono hα.cost_ne_top_of_dist (hkCostInf_le_cost hα)

/-- An optimal pair has expected squared distance exactly equal to squared HK distance. -/
theorem integral_sq_dist_eq_hkDistance_sq_of_optimal (β : FiniteMeasure L)
    {A B : L → PhysicalCone X} {μ ν : HKMeasure X}
    (hA : Measurable A) (hB : Measurable B)
    (hα : AdmissiblePlan μ ν (β.map (fun l ↦ (A l, B l))))
    (hopt : conePlanCost (β.map (fun l ↦ (A l, B l))) = hkCostInf μ ν) :
    (∫ l, dist (A l) (B l) ^ 2 ∂β.toMeasure) = hkDistance μ ν ^ 2 := by
  rw [integral_sq_dist_eq_conePlanCost_toReal β hA hB hα, hopt, hkDistance,
    Real.sq_sqrt ENNReal.toReal_nonneg]

/-- Integrate a common-label cone inequality to the actual HK distances. All four pair
costs are integrable by their prescribed homogeneous marginals. The interpolation
weight lies in the closed unit interval, while the coefficient `K` may have either sign. -/
theorem hkDistance_sq_interpolation_of_integral_label_inequality (β : FiniteMeasure L)
    {A B S W : L → PhysicalCone X} {μa μb μs w : HKMeasure X} {u K : ℝ}
    (hA : Measurable A) (hB : Measurable B) (hS : Measurable S) (hW : Measurable W)
    (hμa : homogeneousMarginal (β.toMeasure.map A) = μa.toFiniteMeasure.toMeasure)
    (hμb : homogeneousMarginal (β.toMeasure.map B) = μb.toFiniteMeasure.toMeasure)
    (hμs : homogeneousMarginal (β.toMeasure.map S) = μs.toFiniteMeasure.toMeasure)
    (hw : homogeneousMarginal (β.toMeasure.map W) = w.toFiniteMeasure.toMeasure)
    (hAB : conePlanCost (β.map (fun l ↦ (A l, B l))) = hkCostInf μa μb)
    (hSW : (∫ l, dist (S l) (W l) ^ 2 ∂β.toMeasure) = hkDistance μs w ^ 2)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hpoint : ∀ᵐ l ∂β.toMeasure,
      (1 - u) * dist (A l) (W l) ^ 2 + u * dist (B l) (W l) ^ 2 ≤
        dist (S l) (W l) ^ 2 + K * u * (1 - u) * dist (A l) (B l) ^ 2) :
    (1 - u) * hkDistance μa w ^ 2 + u * hkDistance μb w ^ 2 ≤
      hkDistance μs w ^ 2 + K * u * (1 - u) * hkDistance μa μb ^ 2 := by
  have haW := admissiblePlan_map_pair_of_homogeneousMarginals β hA hW hμa hw
  have hbW := admissiblePlan_map_pair_of_homogeneousMarginals β hB hW hμb hw
  have hsW := admissiblePlan_map_pair_of_homogeneousMarginals β hS hW hμs hw
  have haB := admissiblePlan_map_pair_of_homogeneousMarginals β hA hB hμa hμb
  have iaW := integrable_sq_dist_of_admissible_pair β hA hW haW
  have ibW := integrable_sq_dist_of_admissible_pair β hB hW hbW
  have isW := integrable_sq_dist_of_admissible_pair β hS hW hsW
  have iaB := integrable_sq_dist_of_admissible_pair β hA hB haB
  have hi := integral_mono_ae ((iaW.const_mul (1 - u)).add (ibW.const_mul u))
    (isW.add (iaB.const_mul (K * u * (1 - u)))) hpoint
  simp only [Pi.add_apply] at hi
  rw [integral_add (iaW.const_mul (1 - u)) (ibW.const_mul u),
    integral_add isW (iaB.const_mul (K * u * (1 - u))),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hSW,
    integral_sq_dist_eq_hkDistance_sq_of_optimal β hA hB haB hAB] at hi
  exact (add_le_add
    (mul_le_mul_of_nonneg_left (hkDistance_sq_le_integral_sq_dist β hA hW haW)
      (sub_nonneg.mpr hu.2))
    (mul_le_mul_of_nonneg_left (hkDistance_sq_le_integral_sq_dist β hB hW hbW) hu.1)).trans hi

/-- Cost-based form of the integration theorem, requiring optimality of precisely
the endpoint pair and the middle-observer pair. -/
theorem hkDistance_sq_interpolation_of_label_inequality (β : FiniteMeasure L)
    {A B S W : L → PhysicalCone X} {μa μb μs w : HKMeasure X} {u K : ℝ}
    (hA : Measurable A) (hB : Measurable B) (hS : Measurable S) (hW : Measurable W)
    (hμa : homogeneousMarginal (β.toMeasure.map A) = μa.toFiniteMeasure.toMeasure)
    (hμb : homogeneousMarginal (β.toMeasure.map B) = μb.toFiniteMeasure.toMeasure)
    (hμs : homogeneousMarginal (β.toMeasure.map S) = μs.toFiniteMeasure.toMeasure)
    (hw : homogeneousMarginal (β.toMeasure.map W) = w.toFiniteMeasure.toMeasure)
    (hAB : conePlanCost (β.map (fun l ↦ (A l, B l))) = hkCostInf μa μb)
    (hSW : conePlanCost (β.map (fun l ↦ (S l, W l))) = hkCostInf μs w)
    (hu : u ∈ Icc (0 : ℝ) 1)
    (hpoint : ∀ᵐ l ∂β.toMeasure,
      (1 - u) * dist (A l) (W l) ^ 2 + u * dist (B l) (W l) ^ 2 ≤
        dist (S l) (W l) ^ 2 + K * u * (1 - u) * dist (A l) (B l) ^ 2) :
    (1 - u) * hkDistance μa w ^ 2 + u * hkDistance μb w ^ 2 ≤
      hkDistance μs w ^ 2 + K * u * (1 - u) * hkDistance μa μb ^ 2 := by
  exact hkDistance_sq_interpolation_of_integral_label_inequality β hA hB hS hW
    hμa hμb hμs hw hAB
    (integral_sq_dist_eq_hkDistance_sq_of_optimal β hS hW
      (admissiblePlan_map_pair_of_homogeneousMarginals β hS hW hμs hw) hSW) hu hpoint

end EVIPaper
