module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.PhysicalScale
public import EVIPaper.Found.G.PhysicalTopology

/-! Author: codex. Exact radial, cost and metric scaling for the physical
cone. These are pointwise foundations for measure rescaling, not an HK
scaling identity or a normalization theorem for plans. -/

@[expose] public section

namespace EVIPaper.PhysicalCone

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*}

@[simp] theorem scale_apex (t : ℝ) : scale t (apex : PhysicalCone X) = apex := by
  simp [scale, apex]

theorem scale_of_nonpos {t : ℝ} (ht : t ≤ 0) (p : PhysicalCone X) : scale t p = apex := by
  simp [scale, not_lt.mpr ht]

@[simp] theorem scale_zero (p : PhysicalCone X) : scale 0 p = apex :=
  scale_of_nonpos le_rfl p

theorem scale_positive {t : ℝ} (ht : 0 < t) (p : X × Ioi (0 : ℝ)) :
    scale t (positive p) = positive (p.1, ⟨t * p.2, mul_pos ht p.2.2⟩) := by
  simp [scale, positive, ht]

@[simp] theorem scale_one (p : PhysicalCone X) : scale 1 p = p := by
  rcases p with ⟨u | q⟩
  · cases u; simp [scale, apex]
  · simp [scale, positive]

theorem radius_scale {t : ℝ} (ht : 0 ≤ t) (p : PhysicalCone X) :
    radius (scale t p) = t * radius p := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rcases p with ⟨u | q⟩
  · simp [scale, radius, ht, apex]
  · simp [scale, radius, positive, ht]

theorem scale_mul {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (p : PhysicalCone X) :
    scale s (scale t p) = scale (s * t) p := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rcases p with ⟨u | q⟩
  · simp [scale, hs, ht, mul_pos hs ht, apex]
  · simp [scale, hs, ht, mul_pos hs ht, positive, mul_assoc]

/-- Simultaneous scaling preserves the base angle and multiplies squared cost by t². -/
theorem costSq_scale [Dist X] {t : ℝ} (ht : 0 ≤ t) (p q : PhysicalCone X) :
    costSq (scale t p) (scale t q) = t ^ 2 * costSq p q := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rcases p with ⟨u | p⟩ <;> rcases q with ⟨v | q⟩ <;>
    simp [scale, ht, apex, positive, costSq, radius] <;> ring

theorem cost_scale [Dist X] {t : ℝ} (ht : 0 ≤ t) (p q : PhysicalCone X) :
    cost (scale t p) (scale t q) = ENNReal.ofReal (t ^ 2) * cost p q := by
  rw [cost, costSq_scale ht, ENNReal.ofReal_mul (sq_nonneg t)]
  rfl

theorem dist_scale [MetricSpace X] {t : ℝ} (ht : 0 ≤ t) (p q : PhysicalCone X) :
    dist (scale t p) (scale t q) = t * dist p q := by
  have hs : dist (scale t p) (scale t q) ^ 2 = (t * dist p q) ^ 2 := by
    rw [dist_sq, mul_pow, dist_sq, costSq_scale ht]
  nlinarith [dist_nonneg (x := scale t p) (y := scale t q),
    mul_nonneg ht (dist_nonneg (x := p) (y := q))]

theorem continuous_scale_const [MetricSpace X] {t : ℝ} (ht : 0 ≤ t) :
    Continuous (scale t : PhysicalCone X → PhysicalCone X) := by
  have h : LipschitzWith ⟨t, ht⟩ (scale t : PhysicalCone X → PhysicalCone X) :=
    LipschitzWith.of_dist_le_mul fun p q ↦ le_of_eq (dist_scale ht p q)
  exact h.continuous

theorem dist_scale_same_point [MetricSpace X] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (p : PhysicalCone X) : dist (scale s p) (scale t p) = |s - t| * radius p := by
  rcases eq_or_lt_of_le hs with rfl | hs
  · simp [radius_scale ht, abs_of_nonneg ht]
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp [radius_scale hs.le, abs_of_nonneg hs.le]
  rcases p with ⟨u | p⟩
  · simp [scale, hs, ht, apex, radius]
  change dist (scale s (positive p)) (scale t (positive p)) = _
  rw [scale_positive hs, scale_positive ht, dist_positive_same_base]
  change |s * p.2.1 - t * p.2.1| = |s - t| * p.2.1
  rw [← sub_mul, abs_mul, abs_of_pos p.2.2]

/-- Joint continuity includes varying scale and the apex boundary. -/
theorem continuous_scale_nonneg [MetricSpace X] :
    Continuous (fun z : Ici (0 : ℝ) × PhysicalCone X ↦ scale z.1 z.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  have hbound : Continuous (fun z : Ici (0 : ℝ) × PhysicalCone X ↦
      (z.1 : ℝ) * dist z.2 q.2 + |(z.1 : ℝ) - q.1| * radius q.2) := by fun_prop
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun z ↦ ?_) (by simpa using hbound.tendsto q)
  calc dist (scale z.1 z.2) (scale q.1 q.2)
    _ ≤ dist (scale z.1 z.2) (scale z.1 q.2) + dist (scale z.1 q.2) (scale q.1 q.2) :=
      dist_triangle _ _ _
    _ = _ := by rw [dist_scale z.1.2, dist_scale_same_point z.1.2 q.1.2]

theorem scale_max_zero (t : ℝ) (p : PhysicalCone X) : scale (max t 0) p = scale t p := by
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
  · rw [max_eq_right (le_of_not_ge ht), scale_zero, scale_of_nonpos (le_of_not_ge ht)]

/-- The total operation, clamped to the apex for negative factors, is continuous. -/
theorem continuous_scale [MetricSpace X] :
    Continuous (fun z : ℝ × PhysicalCone X ↦ scale z.1 z.2) := by
  have h := continuous_scale_nonneg (X := X) |>.comp
    (show Continuous (fun z : ℝ × PhysicalCone X ↦
      ((⟨max z.1 0, le_max_right _ _⟩ : Ici (0 : ℝ)), z.2)) from by fun_prop)
  simpa only [Function.comp_def, scale_max_zero] using h

theorem measurable_scale [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun z : ℝ × PhysicalCone X ↦ scale z.1 z.2) :=
  continuous_scale.measurable

theorem scale_inv_cancel {t : ℝ} (ht : 0 < t) (p : PhysicalCone X) :
    scale t (scale t⁻¹ p) = p := by
  rw [scale_mul ht.le (inv_pos.mpr ht).le, mul_inv_cancel₀ ht.ne', scale_one]

theorem scale_inv_radius_positive (p : X × Ioi (0 : ℝ)) :
    scale (radius (positive p))⁻¹ (positive p) = unitLift p.1 := by
  rw [radius_positive, scale_positive (inv_pos.mpr p.2.2)]
  simp [unitLift, inv_mul_cancel₀ p.2.2.ne']

/-- The apex has a defined image, so normalization needs no chosen base point. -/
theorem measurable_normalize [MetricSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (fun p : PhysicalCone X ↦ scale (radius p)⁻¹ p) :=
  measurable_scale.comp (measurable_radius.inv.prodMk measurable_id)

end EVIPaper.PhysicalCone
