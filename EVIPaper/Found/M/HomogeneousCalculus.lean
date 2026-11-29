module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.HomogeneousTest
public import EVIPaper.Found.M.Homogeneous
public import EVIPaper.Found.G.PhysicalScaling

/-! Author: codex. Integral and rescaling identities for the actual
homogeneous marginal. All measure equalities use nonnegative test functions. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

namespace PhysicalCone

variable {X : Type*}

@[simp] theorem liftTest_apex (f : X → ℝ≥0∞) : liftTest f apex = 0 := rfl

@[simp] theorem liftTest_positive (f : X → ℝ≥0∞) (p : X × Ioi (0 : ℝ)) :
    liftTest f (positive p) = ENNReal.ofReal ((p.2 : ℝ) ^ 2) * f p.1 := rfl

theorem measurable_liftTest [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (liftTest f) :=
  (measurable_const.sumElim
    (((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal.mul
      (hf.comp measurable_fst))).comp measurableEquiv.measurable

theorem liftTest_scale (f : X → ℝ≥0∞) {t : ℝ} (ht : 0 ≤ t) (p : PhysicalCone X) :
    liftTest f (scale t p) = ENNReal.ofReal (t ^ 2) * liftTest f p := by
  rcases eq_or_lt_of_le ht with rfl | ht
  · simp
  rcases p with ⟨u | p⟩ <;>
    simp [scale, ht, liftTest, positive, apex, mul_pow,
      ENNReal.ofReal_mul (sq_nonneg t), mul_assoc]

theorem liftTest_scale_inv (f : X → ℝ≥0∞) {t : ℝ} (ht : 0 < t) (p : PhysicalCone X) :
    ENNReal.ofReal (t ^ 2) * liftTest f (scale t⁻¹ p) = liftTest f p := by
  rw [liftTest_scale f (inv_pos.mpr ht).le, ← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg t)]
  have h : t ^ 2 * (t⁻¹) ^ 2 = 1 := by field_simp
  rw [h, ENNReal.ofReal_one, one_mul]

/-- Ordinary tests after unit normalization equal the corresponding homogeneous tests. -/
theorem weight_normalize_test (f : PhysicalCone X → ℝ≥0∞) (p : PhysicalCone X) :
    ENNReal.ofReal (radius p ^ 2) * f (scale (radius p)⁻¹ p) =
      liftTest (fun x ↦ f (unitLift x)) p := by
  rcases p with ⟨u | p⟩
  · simp [radius, liftTest]
  change ENNReal.ofReal (radius (positive p) ^ 2) *
    f (scale (radius (positive p))⁻¹ (positive p)) = _
  rw [scale_inv_radius_positive]
  rfl

end PhysicalCone

variable {X : Type*} [MeasurableSpace X]

/-- Integrating against the homogeneous marginal is integration of the lifted test. -/
theorem lintegral_homogeneousMarginal (α : Measure (PhysicalCone X))
    {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂homogeneousMarginal α = ∫⁻ p, liftTest f p ∂α := by
  have hs : MeasurableSet (range (positive : X × Ioi (0 : ℝ) → PhysicalCone X)) :=
    embedding_positive.measurableSet_range
  have hz : ∫⁻ p in (range (positive : X × Ioi (0 : ℝ) → PhysicalCone X))ᶜ,
      liftTest f p ∂α = 0 := by
    apply setLIntegral_eq_zero hs.compl
    intro p hp
    rcases p with ⟨u | p⟩
    · rfl
    · exact False.elim (hp ⟨p, rfl⟩)
  have hw : Measurable (fun p : X × Ioi (0 : ℝ) ↦ ENNReal.ofReal ((p.2 : ℝ) ^ 2)) :=
    ((measurable_subtype_coe.comp measurable_snd).pow_const 2).ennreal_ofReal
  have hg : Measurable (fun p : X × Ioi (0 : ℝ) ↦ f p.1) := hf.comp measurable_fst
  rw [homogeneousMarginal, lintegral_map hf measurable_fst,
    lintegral_withDensity_eq_lintegral_mul _ hw hg]
  calc
    _ = ∫⁻ p, liftTest f p ∂((α.comap positive).map positive) :=
      (embedding_positive.lintegral_map _).symm
    _ = ∫⁻ p in range (positive : X × Ioi (0 : ℝ) → PhysicalCone X), liftTest f p ∂α := by
      rw [embedding_positive.map_comap]
    _ = _ := by simpa only [hz, add_zero] using lintegral_add_compl (liftTest f) hs (μ := α)

/-- Variable positive rescaling preserves homogeneous mass after its squared
weight; the zero-scale part is removed, not silently retained. -/
theorem homogeneousMarginal_weighted_scale_inv [MetricSpace X] [BorelSpace X]
    {Ω : Type*} [MeasurableSpace Ω] (β : Measure Ω)
    {u : Ω → PhysicalCone X} {t : Ω → ℝ} (hu : Measurable u) (ht : Measurable t)
    (ht0 : ∀ w, 0 ≤ t w) :
    homogeneousMarginal ((β.withDensity (fun w ↦ ENNReal.ofReal (t w ^ 2))).map
      (fun w ↦ scale (t w)⁻¹ (u w))) =
    homogeneousMarginal ((β.restrict {w | 0 < t w}).map u) := by
  have hw : Measurable (fun w ↦ ENNReal.ofReal (t w ^ 2)) := (ht.pow_const 2).ennreal_ofReal
  have hφ : Measurable (fun w ↦ scale (t w)⁻¹ (u w)) :=
    measurable_scale.comp (ht.inv.prodMk hu)
  have hs : MeasurableSet {w | 0 < t w} := measurableSet_lt measurable_const ht
  apply Measure.ext_of_lintegral
  intro f hf
  have hft : Measurable (fun w ↦ liftTest f (scale (t w)⁻¹ (u w))) :=
    (measurable_liftTest hf).comp hφ
  rw [lintegral_homogeneousMarginal _ hf, lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) hφ,
    lintegral_map (measurable_liftTest hf) hu,
    lintegral_withDensity_eq_lintegral_mul _ hw hft]
  calc
    _ = ∫⁻ w, {w | 0 < t w}.indicator (fun w ↦ liftTest f (u w)) w ∂β := by
      apply lintegral_congr
      intro w
      by_cases h : 0 < t w
      · simpa [Set.indicator, h] using liftTest_scale_inv f h (u w)
      · have hz : t w = 0 := le_antisymm (le_of_not_gt h) (ht0 w)
        simp [hz]
    _ = _ := lintegral_indicator hs _

/-- Unit normalization of the radius-weighted cone measure gives the unit
lift of its homogeneous marginal, including the zero and empty-base cases. -/
theorem normalize_weighted_eq_unitLift [MetricSpace X] [BorelSpace X]
    (α : Measure (PhysicalCone X)) :
    (α.withDensity (fun p ↦ ENNReal.ofReal (radius p ^ 2))).map
      (fun p ↦ scale (radius p)⁻¹ p) = (homogeneousMarginal α).map unitLift := by
  apply Measure.ext_of_lintegral
  intro f hf
  have hw : Measurable (fun p : PhysicalCone X ↦ ENNReal.ofReal (radius p ^ 2)) :=
    (measurable_radius.pow_const 2).ennreal_ofReal
  have hfu : Measurable (fun x : X ↦ f (unitLift x)) := hf.comp measurable_unitLift
  have hfn : Measurable (fun p : PhysicalCone X ↦ f (scale (radius p)⁻¹ p)) :=
    hf.comp measurable_normalize
  rw [lintegral_map hf measurable_normalize,
    lintegral_map hf measurable_unitLift,
    lintegral_homogeneousMarginal _ hfu,
    lintegral_withDensity_eq_lintegral_mul _ hw hfn]
  exact lintegral_congr fun p ↦ weight_normalize_test f p

end EVIPaper
