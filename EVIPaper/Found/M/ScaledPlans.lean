module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.TwoRadiusCost
public import EVIPaper.Found.M.HomogeneousGluing

/-! Author: codex. Independent changes of radius on homogeneous cone plans. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

@[simp] theorem HKMeasure.scaleRadius_zero (μ : HKMeasure X) : μ.scaleRadius 0 = ⟨0⟩ := by
  simp [scaleRadius]

@[simp] theorem HKMeasure.scaleRadius_one (μ : HKMeasure X) : μ.scaleRadius 1 = μ := by
  simp [scaleRadius]

theorem HKMeasure.scaleRadius_mul (μ : HKMeasure X) (r s : ℝ≥0) :
    (μ.scaleRadius r).scaleRadius s = μ.scaleRadius (s * r) := by
  simp only [scaleRadius, mul_pow, mul_smul]

theorem HKMeasure.scaleRadius_mass (μ : HKMeasure X) (r : ℝ≥0) :
    ((μ.scaleRadius r).toFiniteMeasure : Measure X) univ =
      (r ^ 2 : ℝ≥0) * (μ.toFiniteMeasure : Measure X) univ := by
  simp [scaleRadius, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]

variable [MetricSpace X] [BorelSpace X]

/-- A homogeneous marginal picks up the square of the factor under constant rescaling. -/
theorem homogeneousMarginal_map_scale (α : Measure (PhysicalCone X)) (r : ℝ≥0) :
    homogeneousMarginal (α.map (scale (r : ℝ))) = (r ^ 2) • homogeneousMarginal α := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_homogeneousMarginal _ hf, lintegral_map (measurable_liftTest hf)
    (continuous_scale_const r.coe_nonneg).measurable, lintegral_smul_measure,
    lintegral_homogeneousMarginal _ hf]
  simp_rw [liftTest_scale f r.coe_nonneg]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp [ENNReal.ofReal_pow r.coe_nonneg, ENNReal.smul_def, smul_eq_mul]

variable {μ ν : HKMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

/-- Independent scaling preserves the homogeneous constraints with the specified new endpoints. -/
theorem AdmissiblePlan.scaleRadii (h : AdmissiblePlan μ ν α) (r s : ℝ≥0) :
    AdmissiblePlan (μ.scaleRadius r) (ν.scaleRadius s) (α.map (ConePair.scaleRadii r s)) := by
  have marginal (f : PhysicalCone X × PhysicalCone X → PhysicalCone X) (hf : Measurable f)
      (k : ℝ≥0) (hk : f ∘ ConePair.scaleRadii r s = scale (k : ℝ) ∘ f) :
      homogeneousMarginal (((α : Measure (PhysicalCone X × PhysicalCone X)).map
        (ConePair.scaleRadii r s)).map f) =
        (k ^ 2) • homogeneousMarginal ((α : Measure (PhysicalCone X × PhysicalCone X)).map f) := by
    rw [Measure.map_map hf (ConePair.measurable_scaleRadii r s), hk,
      ← Measure.map_map (continuous_scale_const k.coe_nonneg).measurable hf,
      homogeneousMarginal_map_scale]
  obtain ⟨h₀, h₁⟩ := h
  rw [homogeneousMarginalAt_first] at h₀
  rw [homogeneousMarginalAt_second] at h₁
  constructor
  · rw [homogeneousMarginalAt_first]
    exact (marginal Prod.fst measurable_fst r rfl).trans (congrArg ((r ^ 2) • ·) h₀)
  · rw [homogeneousMarginalAt_second]
    exact (marginal Prod.snd measurable_snd s rfl).trans (congrArg ((s ^ 2) • ·) h₁)

theorem ConePair.map_scaleRadii_inverse (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    {r s : ℝ≥0} (hr : r ≠ 0) (hs : s ≠ 0) :
    (α.map (ConePair.scaleRadii r s)).map (ConePair.scaleRadii r⁻¹ s⁻¹) = α := by
  rw [FiniteMeasureOps.map_map α (ConePair.measurable_scaleRadii r s)
    (ConePair.measurable_scaleRadii r⁻¹ s⁻¹)]
  have hinv : ConePair.scaleRadii r⁻¹ s⁻¹ (X := X) ∘ ConePair.scaleRadii r s = id := by
    funext p
    change (scale (r⁻¹ : ℝ≥0) (scale r p.1), scale (s⁻¹ : ℝ≥0) (scale s p.2)) = p
    rw [scale_mul (r⁻¹).coe_nonneg r.coe_nonneg, scale_mul (s⁻¹).coe_nonneg s.coe_nonneg,
      ← NNReal.coe_mul, ← NNReal.coe_mul, inv_mul_cancel₀ hr, inv_mul_cancel₀ hs]
    simp
  rw [hinv, FiniteMeasureOps.map_id]

/-- Positive factors give a bijection of the full feasible plan sets via reciprocal factors. -/
noncomputable def AdmissiblePlan.scaleRadiiEquiv (μ ν : HKMeasure X) {r s : ℝ≥0}
    (hr : r ≠ 0) (hs : s ≠ 0) :
    {α : FiniteMeasure (PhysicalCone X × PhysicalCone X) // AdmissiblePlan μ ν α} ≃
      {β : FiniteMeasure (PhysicalCone X × PhysicalCone X) //
        AdmissiblePlan (μ.scaleRadius r) (ν.scaleRadius s) β} where
  toFun α := ⟨α.1.map (ConePair.scaleRadii r s), α.2.scaleRadii r s⟩
  invFun β := ⟨β.1.map (ConePair.scaleRadii r⁻¹ s⁻¹), by
    simpa only [HKMeasure.scaleRadius_mul, inv_mul_cancel₀ hr, inv_mul_cancel₀ hs,
      HKMeasure.scaleRadius_one] using β.2.scaleRadii r⁻¹ s⁻¹⟩
  left_inv α := Subtype.ext (ConePair.map_scaleRadii_inverse α.1 hr hs)
  right_inv β := Subtype.ext (by
    simpa only [inv_inv] using ConePair.map_scaleRadii_inverse β.1 (inv_ne_zero hr) (inv_ne_zero hs))

/-- Integrated two-radius identity. Its only endpoint quantities are the two total masses. -/
theorem AdmissiblePlan.cost_scaleRadii_balance [SecondCountableTopology X]
    (h : AdmissiblePlan μ ν α) (r s : ℝ≥0) :
    conePlanCost (α.map (ConePair.scaleRadii r s)) +
        (r * s : ℝ≥0) * ((μ.toFiniteMeasure : Measure X) univ + (ν.toFiniteMeasure : Measure X) univ) =
      (r * s : ℝ≥0) * conePlanCost α + (r ^ 2 : ℝ≥0) * (μ.toFiniteMeasure : Measure X) univ +
        (s ^ 2 : ℝ≥0) * (ν.toFiniteMeasure : Measure X) univ := by
  let left := fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.1 ^ 2)
  let right := fun p : PhysicalCone X × PhysicalCone X ↦ ENNReal.ofReal (radius p.2 ^ 2)
  let c := fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2
  have hl : Measurable left := ((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal
  have hr : Measurable right := ((measurable_radius.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hc : Measurable (fun p ↦ c (ConePair.scaleRadii r s p)) :=
    measurable_cost.comp (ConePair.measurable_scaleRadii r s)
  have hrl : Measurable (fun p ↦ (r ^ 2 : ℝ≥0) * left p) := measurable_const.mul hl
  have hsr : Measurable (fun p ↦ (s ^ 2 : ℝ≥0) * right p) := measurable_const.mul hr
  have hi : (∫⁻ p, c (ConePair.scaleRadii r s p) + (r * s : ℝ≥0) * (left p + right p)
        ∂(α : Measure (PhysicalCone X × PhysicalCone X))) =
      ∫⁻ p, (r * s : ℝ≥0) * c p + (r ^ 2 : ℝ≥0) * left p + (s ^ 2 : ℝ≥0) * right p
        ∂(α : Measure (PhysicalCone X × PhysicalCone X)) :=
    lintegral_congr fun p ↦ cost_scale_two r s p.1 p.2
  rw [lintegral_add_left hc, lintegral_add_right _ hsr, lintegral_add_right _ hrl,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left hl,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const_mul' _ _ ENNReal.coe_ne_top,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top] at hi
  rw [conePlanCost_map α (ConePair.measurable_scaleRadii r s), ← h.first_radial_moment,
    ← h.second_radial_moment]
  exact hi

end EVIPaper
