module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.ConeObserverIntegration
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.G.GeodesicCriterion
public import EVIPaper.Found.M.RadialMoments

/-!
Author: codex. Integrating pointwise physical-cone geodesics against an optimal plan.

The marginal at each time is proved finite from endpoint radial moments. The pairwise
pushforward is admissible and has exactly the scaled endpoint cost. Consequently the
resulting actual finite measures form an HK geodesic. The base may be empty.
-/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MetricSpace X]

/-- A deliberately loose radial bound needs only the cone metric and constant speed. -/
theorem PhysicalCone.radius_sq_le_of_isGeodesicBetween
    {c : ℝ → PhysicalCone X} {p q : PhysicalCone X}
    (hc : Sec2.IsGeodesicBetween c p q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    radius (c t) ^ 2 ≤ 8 * radius p ^ 2 + 2 * radius q ^ 2 := by
  have hspeed : dist p (c t) = t * dist p q := by
    simpa only [hc.2.1, hc.2.2] using hc.1.dist_zero_left ht
  have hdist : dist p q ≤ radius p + radius q := by
    simpa only [dist_apex_left, dist_apex_right] using dist_triangle p apex q
  have hr : radius (c t) ≤ 2 * radius p + radius q := by
    have htriangle := dist_triangle (c t) p apex
    rw [dist_apex_right, dist_apex_right, dist_comm (c t) p, hspeed] at htriangle
    have hs : t * dist p q ≤ dist p q := mul_le_of_le_one_left dist_nonneg ht.2
    nlinarith
  have hnonneg : 0 ≤ 2 * radius p + radius q :=
    add_nonneg (mul_nonneg (by norm_num) (radius_nonneg p)) (radius_nonneg q)
  have hsq := (sq_le_sq₀ (radius_nonneg _) hnonneg).mpr hr
  nlinarith [sq_nonneg (2 * radius p - radius q)]

variable [MeasurableSpace X]

/-- The homogeneous image along any measurable time slice of almost-everywhere cone
geodesics is finite. No optimizer, nonempty base, or separately assumed moment is needed. -/
theorem finite_homogeneousMarginal_of_ae_coneGeodesics
    {μ ν : HKMeasure X} (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hα : AdmissiblePlan μ ν α)
    (e : ℝ → (PhysicalCone X × PhysicalCone X) → PhysicalCone X)
    (hpaths : ∀ᵐ p ∂α.toMeasure, Sec2.IsGeodesicBetween (fun t ↦ e t p) p.1 p.2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (he : Measurable (e t)) :
    IsFiniteMeasure (homogeneousMarginal (α.toMeasure.map (e t))) := by
  constructor
  rw [homogeneousMarginal_mass,
    lintegral_map (measurable_radius.pow_const 2).ennreal_ofReal he]
  have hle : (∫⁻ p, ENNReal.ofReal (radius (e t p) ^ 2) ∂α.toMeasure) ≤
      8 * μ.toFiniteMeasure.toMeasure univ + 2 * ν.toFiniteMeasure.toMeasure univ := by
    calc
      _ ≤ ∫⁻ p, 8 * ENNReal.ofReal (radius p.1 ^ 2) +
          2 * ENNReal.ofReal (radius p.2 ^ 2) ∂α.toMeasure := by
        apply lintegral_mono_ae
        filter_upwards [hpaths] with p hp
        simpa only [ENNReal.ofReal_add
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg (radius p.1)))
            (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (radius p.2))),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8),
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ENNReal.ofReal_ofNat] using
          ENNReal.ofReal_le_ofReal (radius_sq_le_of_isGeodesicBetween hp ht)
      _ = _ := by
        have hm : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
            (8 : ℝ≥0∞) * ENNReal.ofReal (radius p.1 ^ 2)) :=
          measurable_const.mul
            (((measurable_radius.comp measurable_fst).pow_const 2).ennreal_ofReal)
        rw [lintegral_add_left hm,
          lintegral_const_mul' 8 _ (by norm_num),
          lintegral_const_mul' 2 _ (by norm_num),
          hα.first_radial_moment, hα.second_radial_moment]
  exact hle.trans_lt (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _),
      ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩)

variable [BorelSpace X] [SecondCountableTopology X]

/-- The time-pair pushforward has precisely the squared time increment times the
original cost, including equal times and endpoint or apex degeneracies. -/
theorem conePlanCost_map_coneGeodesics
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (e : ℝ → (PhysicalCone X × PhysicalCone X) → PhysicalCone X)
    (hpaths : ∀ᵐ p ∂α.toMeasure, Sec2.IsGeodesicBetween (fun t ↦ e t p) p.1 p.2)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (hes : Measurable (e s)) (het : Measurable (e t)) :
    conePlanCost (α.map (fun p ↦ (e s p, e t p))) =
      ENNReal.ofReal ((t - s) ^ 2) * conePlanCost α := by
  rw [conePlanCost_map α (hes.prodMk het)]
  calc
    _ = ∫⁻ p, ENNReal.ofReal ((t - s) ^ 2) * cost p.1 p.2 ∂α.toMeasure := by
      apply lintegral_congr_ae
      filter_upwards [hpaths] with p hp
      have hd := hp.1.dist_eq s hs t ht
      rw [show e 0 p = p.1 from hp.2.1, show e 1 p = p.2 from hp.2.2] at hd
      rw [cost_eq_ofReal_dist_sq, cost_eq_ofReal_dist_sq, hd, mul_pow, sq_abs,
        ENNReal.ofReal_mul (sq_nonneg _)]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

variable [CompleteSpace X]

/-- A supplied curve equal to the homogeneous images of almost-everywhere pointwise
cone geodesics is an actual HK geodesic whenever the original endpoint plan is optimal. -/
theorem isGeodesicBetween_of_optimal_conePaths
    {μ ν : HKMeasure X} (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hα : AdmissiblePlan μ ν α) (hopt : conePlanCost α = hkCostInf μ ν)
    (e : ℝ → (PhysicalCone X × PhysicalCone X) → PhysicalCone X)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (e t))
    (hpaths : ∀ᵐ p ∂α.toMeasure, Sec2.IsGeodesicBetween (fun t ↦ e t p) p.1 p.2)
    {γ : ℝ → HKMeasure X}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1,
      (γ t).toFiniteMeasure.toMeasure = homogeneousMarginal (α.toMeasure.map (e t))) :
    Sec2.IsGeodesicBetween γ μ ν := by
  have hz : γ 0 = μ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change (γ 0).toFiniteMeasure.toMeasure = μ.toFiniteMeasure.toMeasure
    have he₀ : e 0 =ᵐ[α.toMeasure] Prod.fst := hpaths.mono fun _ hp ↦ hp.2.1
    rw [hγ 0 Sec2.zero_mem_unit, Measure.map_congr he₀]
    simpa only [homogeneousMarginalAt, ite_true] using hα.1
  have ho : γ 1 = ν := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change (γ 1).toFiniteMeasure.toMeasure = ν.toFiniteMeasure.toMeasure
    have he₁ : e 1 =ᵐ[α.toMeasure] Prod.snd := hpaths.mono fun _ hp ↦ hp.2.2
    rw [hγ 1 Sec2.one_mem_unit, Measure.map_congr he₁]
    simpa only [homogeneousMarginalAt, Fin.one_eq_zero_iff, Nat.reduceEqDiff,
      ite_false] using hα.2
  refine ⟨Sec2.IsGeodesic.of_dist_le ?_, hz, ho⟩
  intro s hs t ht
  rw [hz, ho]
  have hadm := admissiblePlan_map_pair_of_homogeneousMarginals α
    (he s hs) (he t ht) (hγ s hs).symm (hγ t ht).symm
  have hbound := ENNReal.toReal_mono hadm.cost_ne_top_of_dist (hkCostInf_le_cost hadm)
  rw [conePlanCost_map_coneGeodesics α e hpaths hs ht (he s hs) (he t ht), hopt,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hbound
  have hsq : dist (γ s) (γ t) ^ 2 ≤ (|t - s| * dist μ ν) ^ 2 := by
    simpa only [HKMeasure.dist_eq_hkDistance, hkDistance, mul_pow, sq_abs,
      Real.sq_sqrt ENNReal.toReal_nonneg] using hbound
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) dist_nonneg)).mp hsq

/-- Construct the genuine HK geodesic from an optimal cone plan and a measurable
selection of constant-speed cone paths on an almost-everywhere set of its endpoints.
Outside `[0,1]` the total curve is set equal to the first endpoint. -/
theorem exists_hkGeodesic_of_optimal_conePaths
    {μ ν : HKMeasure X} (α : FiniteMeasure (PhysicalCone X × PhysicalCone X))
    (hα : AdmissiblePlan μ ν α) (hopt : conePlanCost α = hkCostInf μ ν)
    (e : ℝ → (PhysicalCone X × PhysicalCone X) → PhysicalCone X)
    (he : ∀ t ∈ Icc (0 : ℝ) 1, Measurable (e t))
    (hpaths : ∀ᵐ p ∂α.toMeasure, Sec2.IsGeodesicBetween (fun t ↦ e t p) p.1 p.2) :
    ∃ γ : ℝ → HKMeasure X, Sec2.IsGeodesicBetween γ μ ν ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        (γ t).toFiniteMeasure.toMeasure = homogeneousMarginal (α.toMeasure.map (e t)) := by
  classical
  let γ (t : ℝ) : HKMeasure X :=
    if ht : t ∈ Icc (0 : ℝ) 1 then
      ⟨⟨homogeneousMarginal (α.toMeasure.map (e t)),
        finite_homogeneousMarginal_of_ae_coneGeodesics α hα e hpaths ht (he t ht)⟩⟩
    else μ
  have hγ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (γ t).toFiniteMeasure.toMeasure = homogeneousMarginal (α.toMeasure.map (e t)) := by
    simp only [γ, dite_eq_left ht, FiniteMeasure.toMeasure_mk]
  exact ⟨γ, isGeodesicBetween_of_optimal_conePaths α hα hopt e he hpaths hγ, hγ⟩

end EVIPaper
