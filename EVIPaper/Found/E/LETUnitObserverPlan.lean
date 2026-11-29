module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.E.TransportGrowth
import Mathlib.Tactic

/-! Author: codex. A unit-source realization of an optimal LET plan under positive
two-sided density bounds. The labels keep both ordinary base coordinates. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- An optimal observer coupling over ordinary labels. The source radius is one and the
observer has a measurable radius on the second ordinary base coordinate. -/
structure UnitObserverPlan (μ w : FiniteMeasure X) (C D : ℝ) where
  labels : FiniteMeasure (X × X)
  radius : X × X → ℝ≥0
  measurable_radius : Measurable radius
  first : labels.toMeasure.fst = μ.toMeasure
  second : transportGrowthMeasure labels.toMeasure Prod.snd radius = w.toMeasure
  cost : (∫ z, dist (unitLift z.1) (scale (radius z) (unitLift z.2)) ^ 2 ∂labels.toMeasure) =
    hkDistance ⟨μ⟩ ⟨w⟩ ^ 2
  bounds : ∀ᵐ z ∂labels.toMeasure, C ≤ (radius z : ℝ) ∧ (radius z : ℝ) ≤ C⁻¹ ∧ dist z.1 z.2 ≤ D

namespace UnitObserverPlan

variable {μ w : FiniteMeasure X} {C D : ℝ} (P : UnitObserverPlan μ w C D)

/-- The physical observer above the second ordinary base coordinate. -/
noncomputable def observer (z : X × X) : PhysicalCone X := scale (P.radius z) (unitLift z.2)

theorem measurable_observer : Measurable P.observer :=
  ConeCoordinates.measurable_project.comp (measurable_snd.prodMk P.measurable_radius)

theorem homogeneous_observer : homogeneousMarginal (P.labels.toMeasure.map P.observer) = w := by
  let F := fun z : X × X ↦ (z.2, P.radius z)
  have hF : Measurable F := measurable_snd.prodMk P.measurable_radius
  change homogeneousMarginal (P.labels.toMeasure.map (ConeCoordinates.project ∘ F)) = _
  rw [← Measure.map_map ConeCoordinates.measurable_project hF, ConeCoordinates.homogeneousMarginal_project]
  exact (radialMarginal_transportGrowthMeasure _ measurable_snd P.measurable_radius).trans P.second

end UnitObserverPlan

private theorem map_pullback_weight {Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z]
    (η : Measure Y) {T : Y → Z} {f : Z → ℝ≥0∞} (hT : Measurable T) (hf : Measurable f) :
    (η.withDensity (f ∘ T)).map T = (η.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hT]
  rfl

omit [MetricSpace X] in
private theorem inverseLift_eq_scale_unit (m μ : Measure X) (x : X) :
    inverseLift m μ x = scale (√(inverseWeight m μ x)) (unitLift x) := by
  rw [unitLift, scale_positive (Real.sqrt_pos.mpr (inverseWeight_pos m μ x))]
  exact congrArg positive (Prod.ext rfl (Subtype.ext (mul_one _).symm))

private theorem sqrt_ratio_bounds {a b C : ℝ} (hC : 0 < C)
    (ha : C ≤ a ∧ a ≤ C⁻¹) (hb : C ≤ b ∧ b ≤ C⁻¹) :
    C ≤ √(a / b) ∧ √(a / b) ≤ C⁻¹ := by
  have hb' := hC.trans_le hb.1
  have hr := div_nonneg (hC.trans_le ha.1).le hb'.le
  constructor
  · apply (Real.le_sqrt hC.le hr).mpr
    apply (le_div_iff₀ hb').mpr
    calc
      C ^ 2 * b ≤ C ^ 2 * C⁻¹ := mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)
      _ = C := by field_simp
      _ ≤ a := ha.1
  · apply Real.sqrt_le_iff.mpr ⟨(inv_pos.mpr hC).le, (div_le_iff₀ hb').mpr ?_⟩
    calc
      a ≤ C⁻¹ := ha.2
      _ = C⁻¹ ^ 2 * C := by field_simp
      _ ≤ C⁻¹ ^ 2 * b := mul_le_mul_of_nonneg_left hb.1 (sq_nonneg _)

variable [BorelSpace X] [SecondCountableTopology X] {μ w : FiniteMeasure X}

private theorem integral_inversePair_cost_of_full (γ : OrdinaryPlan μ w)
    (hmin : ∀ π : OrdinaryPlan μ w, objective μ w γ.1 ≤ objective μ w π.1)
    (h₀ : ∀ᵐ x ∂μ.toMeasure, x ∈ activeSet γ.1.toMeasure.fst μ)
    (h₁ : ∀ᵐ y ∂w.toMeasure, y ∈ activeSet γ.1.toMeasure.snd w) :
    (∫⁻ z, PhysicalCone.cost (inversePair μ w γ.1 z).1 (inversePair μ w γ.1 z).2
      ∂γ.1.toMeasure) = hkCostInf ⟨μ⟩ ⟨w⟩ := by
  let β := γ.1.map (inversePair μ w γ.1)
  have ha := inversePair_admissible μ w γ.1 γ.2.1 γ.2.2
  have hleft : homogeneousMarginalAt 0 β = μ.toMeasure :=
    ha.1.trans (Measure.restrict_eq_self_of_ae_mem h₀)
  have hright : homogeneousMarginalAt 1 β = w.toMeasure :=
    ha.2.trans (Measure.restrict_eq_self_of_ae_mem h₁)
  have hcost := (activeLift_relaxedConeCost_of_minimizes γ hmin).2.2
  change relaxedConeCost μ w β = _ at hcost
  rw [relaxedConeCost, hleft, hright, Measure.sub_self, Measure.sub_self] at hcost
  simpa only [Measure.coe_zero, Pi.zero_apply, zero_add, add_zero, β, conePlanCost,
    FiniteMeasure.toMeasure_map, lintegral_map PhysicalCone.measurable_cost
      (measurable_inversePair μ w γ.1)] using hcost

/-- Normalize the source radius of the canonical inverse-density lift of an optimizer to one.
The labels have density equal to the inverse first marginal density. Their observer radius
is the square root of the quotient of the two marginal densities almost everywhere. -/
theorem exists_unitObserverPlan_of_minimizes (γ : OrdinaryPlan μ w)
    (hmin : ∀ π : OrdinaryPlan μ w, objective μ w γ.1 ≤ objective μ w π.1)
    {C D : ℝ} (hC : 0 < C)
    (h₀ : ∀ᵐ x ∂μ.toMeasure, C ≤ (γ.1.toMeasure.fst.rnDeriv μ x).toReal ∧
      (γ.1.toMeasure.fst.rnDeriv μ x).toReal ≤ C⁻¹)
    (h₁ : ∀ᵐ y ∂w.toMeasure, C ≤ (γ.1.toMeasure.snd.rnDeriv w y).toReal ∧
      (γ.1.toMeasure.snd.rnDeriv w y).toReal ≤ C⁻¹)
    (hd : ∀ᵐ z ∂γ.1.toMeasure, dist z.1 z.2 ≤ D) :
    ∃ P : UnitObserverPlan μ w C D, P.labels.toMeasure =
      γ.1.toMeasure.withDensity (fun z ↦ ENNReal.ofReal (inverseWeight γ.1.toMeasure.fst μ z.1)) ∧
      ∀ᵐ z ∂P.labels.toMeasure, (P.radius z : ℝ) =
        √((γ.1.toMeasure.fst.rnDeriv μ z.1).toReal / (γ.1.toMeasure.snd.rnDeriv w z.2).toReal) := by
  let η := γ.1.toMeasure
  let u := inverseWeight η.fst μ
  let v := inverseWeight η.snd w
  have hu := measurable_inverseWeight η.fst (μ : Measure X)
  have hv := measurable_inverseWeight η.snd (w : Measure X)
  have hup (x : X) : 0 < u x := inverseWeight_pos _ _ _
  have hvp (y : X) : 0 < v y := inverseWeight_pos _ _ _
  have ha₀ : ∀ᵐ x ∂μ.toMeasure, x ∈ activeSet η.fst μ :=
    h₀.mono fun _ hx ↦ (hC.trans_le hx.1).ne'
  have ha₁ : ∀ᵐ y ∂w.toMeasure, y ∈ activeSet η.snd w :=
    h₁.mono fun _ hy ↦ (hC.trans_le hy.1).ne'
  let U := fun z : X × X ↦ ENNReal.ofReal (u z.1)
  let V := fun z : X × X ↦ ENNReal.ofReal (v z.2)
  let ν := η.withDensity U
  have hU : Measurable U := (hu.comp measurable_fst).ennreal_ofReal
  have hfst : ν.fst = μ.toMeasure := calc
    ν.fst = η.fst.withDensity (fun x ↦ ENNReal.ofReal (u x)) :=
      map_pullback_weight η (T := Prod.fst) (f := fun x ↦ ENNReal.ofReal (u x))
        measurable_fst hu.ennreal_ofReal
    _ = _ := (withDensity_inverseWeight (m := γ.1.toMeasure.fst) (μ := μ.toMeasure) γ.2.1).trans
      (Measure.restrict_eq_self_of_ae_mem ha₀)
  let labels : FiniteMeasure (X × X) := ⟨ν, ⟨by
    rw [← Measure.fst_univ, hfst]
    exact measure_lt_top _ _⟩⟩
  let q : X × X → ℝ≥0 := fun z ↦ ⟨√(v z.2 / u z.1), Real.sqrt_nonneg _⟩
  have hq : Measurable q := ((hv.comp measurable_snd).div (hu.comp measurable_fst)).sqrt.subtype_mk
  have hsq (z : X × X) : (q z : ℝ) ^ 2 = v z.2 / u z.1 :=
    Real.sq_sqrt (div_pos (hvp _) (hup _)).le
  have huq : U * (fun z ↦ (q z : ℝ≥0∞) ^ 2) = V := by
    funext z
    change ENNReal.ofReal (u z.1) * (q z : ℝ≥0∞) ^ 2 = ENNReal.ofReal (v z.2)
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (q z).coe_nonneg,
      ← ENNReal.ofReal_mul (hup _).le, hsq]
    congr 1
    field_simp [(hup _).ne']
  have hsnd : transportGrowthMeasure ν Prod.snd q = w.toMeasure := calc
    transportGrowthMeasure ν Prod.snd q = (η.withDensity V).snd := by
      change ((η.withDensity U).withDensity _).map Prod.snd = _
      rw [← withDensity_mul η hU (hq.coe_nnreal_ennreal.pow_const 2), huq]
      rfl
    _ = η.snd.withDensity (fun y ↦ ENNReal.ofReal (v y)) :=
      map_pullback_weight η (T := Prod.snd) (f := fun y ↦ ENNReal.ofReal (v y))
        measurable_snd hv.ennreal_ofReal
    _ = _ := (withDensity_inverseWeight (m := γ.1.toMeasure.snd) (μ := w.toMeasure) γ.2.2).trans
      (Measure.restrict_eq_self_of_ae_mem ha₁)
  let src := fun z : X × X ↦ unitLift z.1
  let obs := fun z : X × X ↦ scale (q z) (unitLift z.2)
  have hobs : Measurable obs := ConeCoordinates.measurable_project.comp (measurable_snd.prodMk hq)
  let costFn := fun z ↦ PhysicalCone.cost (src z) (obs z)
  have hcostFn : Measurable costFn :=
    PhysicalCone.measurable_cost.comp ((measurable_unitLift.comp measurable_fst).prodMk hobs)
  have hcost : (∫⁻ z, costFn z ∂ν) = hkCostInf ⟨μ⟩ ⟨w⟩ := by
    rw [show ν = η.withDensity U by rfl, lintegral_withDensity_eq_lintegral_mul η hU hcostFn]
    apply Eq.trans _ (integral_inversePair_cost_of_full γ hmin ha₀ ha₁)
    apply lintegral_congr
    intro z
    have hmul : √(u z.1) * (q z : ℝ) = √(v z.2) := by
      change √(u z.1) * √(v z.2 / u z.1) = _
      rw [Real.sqrt_div (hvp _).le]
      field_simp [(Real.sqrt_pos.mpr (hup _)).ne']
    calc
      U z * costFn z = PhysicalCone.cost (scale (√(u z.1)) (src z))
          (scale (√(u z.1)) (obs z)) := by
        rw [cost_scale (Real.sqrt_nonneg _), Real.sq_sqrt (hup _).le]
      _ = _ := by
        change PhysicalCone.cost (scale (√(u z.1)) (unitLift z.1))
          (scale (√(u z.1)) (scale (q z) (unitLift z.2))) = _
        rw [scale_mul (Real.sqrt_nonneg _) (q z).coe_nonneg, hmul]
        change _ = PhysicalCone.cost (inverseLift η.fst μ z.1) (inverseLift η.snd w z.2)
        rw [inverseLift_eq_scale_unit, inverseLift_eq_scale_unit]
  have hreal : (∫ z, dist (src z) (obs z) ^ 2 ∂ν) = hkDistance ⟨μ⟩ ⟨w⟩ ^ 2 := calc
    _ = ∫ z, (costFn z).toReal ∂ν := by
      apply integral_congr_ae (.of_forall fun z ↦ ?_)
      rw [PhysicalCone.dist_sq, show costFn z = ENNReal.ofReal (costSq (src z) (obs z)) by rfl,
        ENNReal.toReal_ofReal (costSq_nonneg _ _)]
    _ = (∫⁻ z, costFn z ∂ν).toReal :=
      integral_toReal hcostFn.aemeasurable (.of_forall fun z ↦ (cost_ne_top (src z) (obs z)).lt_top)
    _ = _ := by rw [hcost, ← hkDistance_sq, ENNReal.toReal_ofReal (sq_nonneg _)]
  have hqae : ∀ᵐ z ∂η, (q z : ℝ) =
      √((η.fst.rnDeriv μ z.1).toReal / (η.snd.rnDeriv w z.2).toReal) ∧
      C ≤ (q z : ℝ) ∧ (q z : ℝ) ≤ C⁻¹ ∧ dist z.1 z.2 ≤ D := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le h₀),
      ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le h₁), hd] with z hx hy hz
    have hratio : (q z : ℝ) = √((η.fst.rnDeriv μ z.1).toReal /
        (η.snd.rnDeriv w z.2).toReal) := by
      change √(inverseWeight η.snd w z.2 / inverseWeight η.fst μ z.1) = _
      rw [inverseWeight, ite_eq_right (hC.trans_le hy.1).ne',
        inverseWeight, ite_eq_right (hC.trans_le hx.1).ne', inv_div_inv]
    rw [hratio]
    obtain ⟨hl, hu'⟩ := sqrt_ratio_bounds hC hx hy
    exact ⟨rfl, hl, hu', hz⟩
  have hν : ∀ᵐ z ∂ν, (q z : ℝ) =
      √((η.fst.rnDeriv μ z.1).toReal / (η.snd.rnDeriv w z.2).toReal) ∧
      C ≤ (q z : ℝ) ∧ (q z : ℝ) ≤ C⁻¹ ∧ dist z.1 z.2 ≤ D :=
    (withDensity_absolutelyContinuous η U).ae_le hqae
  refine ⟨⟨labels, q, hq, hfst, hsnd, hreal, hν.mono fun _ hz ↦ hz.2⟩, rfl, ?_⟩
  exact hν.mono fun _ hz ↦ hz.1

end EVIPaper.LogEntropyTransport
