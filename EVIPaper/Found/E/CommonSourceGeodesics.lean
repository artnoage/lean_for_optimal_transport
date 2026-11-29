module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.CommonSourceLift
public import EVIPaper.Found.E.HopfLaxCharacteristicPlan
public import EVIPaper.Found.E.ConeObserverIntegration
import Mathlib.Tactic

/-! codex. Couple the midpoint lifts of an arbitrary finite family of HK geodesics. -/

@[expose] public section

namespace EVIPaper
open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory ENNReal NNReal

namespace LogEntropyTransport
open PhysicalCone

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- For a finite family of given HK geodesics from one arbitrary measure, glue the conditional
interior-time labels after weighting by their squared source radii. The normalized cone geodesics
then all start at the same unit lift on a single conull set. -/
theorem exists_commonSource_characteristic_lift (μ : HKMeasure E) (γ : ι → ℝ → HKMeasure E)
    (hγ : ∀ i, Sec2.IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = μ)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ (u : ι → E → EReal) (π : FiniteMeasure (E × (ι → E))),
      let ν := fun i ↦ (γ i s).toFiniteMeasure
      let T := fun i ↦ hopfLaxCharacteristicMap s 0 (u i)
      let q := fun i y ↦ (hopfLaxCharacteristicGrowth s 0 (u i) y).toNNReal
      let P := fun i t ↦ hopfLaxCharacteristicConePoint s t (u i)
      (∀ i, ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u i y) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, transportGrowthMeasure (ν i).toMeasure
        (hopfLaxCharacteristicMap s t (u i))
        (fun y ↦ (hopfLaxCharacteristicGrowth s t (u i) y).toNNReal) =
          (γ i t).toFiniteMeasure.toMeasure) ∧
      (∀ i, ∀ᵐ y ∂(ν i).toMeasure, Sec2.IsGeodesic (fun t ↦ P i t y)) ∧
      (∀ i a b, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
        let α := hopfLaxCharacteristicPlan (γ i s) s a b (u i)
        AdmissiblePlan (γ i a) (γ i b) α ∧ conePlanCost α = ENNReal.ofReal (hkDistance (γ i a) (γ i b) ^ 2)) ∧
      FinitePlan.IsWeightedSourceGluing μ.toFiniteMeasure ν T q π ∧
      (∀ᵐ z ∂π.toMeasure, ∀ i,
        Sec2.IsGeodesic (fun t ↦ scale (q i (z.2 i) : ℝ)⁻¹ (P i t (z.2 i))) ∧
        scale (q i (z.2 i) : ℝ)⁻¹ (P i 0 (z.2 i)) = unitLift z.1) := by
  classical
  have hes (i : ι) : ∃ f g, IsTightOptimalDualPair (γ i 0).toFiniteMeasure
      (γ i 1).toFiniteMeasure 1 f g := by
    obtain ⟨f, g, h, _, _⟩ :=
      exists_tightOptimalDualPair (γ i 0).toFiniteMeasure (γ i 1).toFiniteMeasure zero_lt_one
    exact ⟨f, g, h⟩
  choose f g hd using hes
  let u i y := dualSourcePotential 1 (f i y)
  let ν i := (γ i s).toFiniteMeasure
  let T i := hopfLaxCharacteristicMap s 0 (u i)
  let q i y := (hopfLaxCharacteristicGrowth s 0 (u i) y).toNNReal
  let P i t := hopfLaxCharacteristicConePoint s t (u i)
  have hu i y : ((-1 / 2 : ℝ) : EReal) ≤ u i y := half_floor_le_dualSourcePotential_one _
  have ht (i : ι) (t : ℝ) (ht : t ∈ Icc 0 1) : transportGrowthMeasure (ν i).toMeasure
      (hopfLaxCharacteristicMap s t (u i)) (fun y ↦ (hopfLaxCharacteristicGrowth s t (u i) y).toNNReal) =
      (γ i t).toFiniteMeasure.toMeasure :=
    ((hd i).characteristic_monge (hγ i) hs hs' ht).weightedImage
  have source (i : ι) : transportGrowthMeasure (ν i).toMeasure (T i) (q i) = μ.toFiniteMeasure.toMeasure := by
    simpa only [h₀ i] using ht i 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨π, hg⟩ := FinitePlan.exists_weightedSourceGluing μ.toFiniteMeasure ν T q
    (fun i ↦ measurable_hopfLaxCharacteristicMap hs hs' (hu i) 0)
    (fun i ↦ measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' (hu i) 0) source
  have raw (i : ι) : ∀ᵐ y ∂(ν i).toMeasure, Sec2.IsGeodesic (fun t ↦ P i t y) :=
    ((hd i).ae_characteristicConePoint_isGeodesic (hγ i) hs hs').mono fun _ h ↦ h.1
  refine ⟨u, π, hu, ht, raw, (fun i _ _ ha hb ↦ (hd i).characteristicPlan_optimal (hγ i) hs hs' ha hb),
    hg, ae_all_iff.mpr fun i ↦ ?_⟩
  have hpull : ∀ᵐ z ∂π.toMeasure, Sec2.IsGeodesic (fun t ↦ P i t (z.2 i)) := by
    apply ae_of_ae_map (μ := π.toMeasure) (f := fun z ↦ z.2 i)
      (p := fun y ↦ Sec2.IsGeodesic (fun t ↦ P i t y))
      ((measurable_pi_apply i).comp measurable_snd).aemeasurable
    rw [hg.label_eq]
    exact (raw i).filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr (withDensity_absolutelyContinuous ..))
  filter_upwards [hpull, hg.ae_support] with z hz hzi
  obtain ⟨hq, hx⟩ := hzi i
  have hpos : 0 < (q i (z.2 i) : ℝ) := by exact_mod_cast hq
  refine ⟨⟨fun a ha b hb ↦ ?_⟩, ?_⟩
  · rw [dist_scale (inv_nonneg.mpr hpos.le), dist_scale (inv_nonneg.mpr hpos.le), hz.dist_eq a ha b hb]
    ring
  · change scale _ (scale (q i (z.2 i) : ℝ) (unitLift (T i (z.2 i)))) = _
    rw [scale_mul (inv_nonneg.mpr hpos.le) hpos.le, inv_mul_cancel₀ hpos.ne', scale_one, hx]

/-- One finite label measure for a whole family of actual HK geodesics from an arbitrary
common endpoint. Every closed-time homogeneous marginal and every individual squared
endpoint cost is exact. On each apex-source fibre at most one of the curves moves. -/
theorem exists_complete_characteristic_lifts {m : ℕ} (μ : HKMeasure E) (γ : Fin m → ℝ → HKMeasure E)
    (hγ : ∀ i, Sec2.IsGeodesic (γ i)) (h₀ : ∀ i, γ i 0 = μ) :
    ∃ (β : FiniteMeasure (CommonSourceLift.Labels (Fin m) E))
      (z : Fin m → CommonSourceLift.Labels (Fin m) E → ℝ → PhysicalCone E),
      (∀ i t, Measurable (fun l ↦ z i l t)) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → homogeneousMarginal (β.toMeasure.map (fun l ↦ z i l t)) =
        (γ i t).toFiniteMeasure.toMeasure) ∧
      (∀ i, (∫ l, dist (z i l 0) (z i l 1) ^ 2 ∂β.toMeasure) = dist (γ i 0) (γ i 1) ^ 2) ∧
      ∀ᵐ l ∂β.toMeasure, (∀ i, Sec2.IsGeodesic (z i l)) ∧
        ((∃ x, ∀ i, z i l 0 = unitLift x) ∨
          (∃ j, (∀ i, z i l 0 = apex) ∧ ∀ i, i ≠ j → ∀ t, z i l t = apex)) := by
  classical
  let s : ℝ := 1 / 2
  have hs : 0 < s := by norm_num [s]
  have hs' : s < 1 := by norm_num [s]
  obtain ⟨u, π, hu, _, raw, plans, hg, hcommon⟩ := exists_commonSource_characteristic_lift μ γ hγ h₀ hs hs'
  let ν (i : Fin m) := (γ i s).toFiniteMeasure
  let T i := hopfLaxCharacteristicMap s 0 (u i)
  let q i y := (hopfLaxCharacteristicGrowth s 0 (u i) y).toNNReal
  let P i t := hopfLaxCharacteristicConePoint s t (u i)
  let β := CommonSourceLift.law π ν q
  let z := CommonSourceLift.path q P
  have hq i : Measurable (q i) := measurable_hopfLaxCharacteristicGrowth_toNNReal hs hs' (hu i) 0
  have hP i t : Measurable (P i t) := measurable_hopfLaxCharacteristicConePoint hs hs' (hu i) t
  have hZ i t : Measurable (fun l ↦ z i l t) := CommonSourceLift.measurable_path q P i t (hq i) (hP i t)
  refine ⟨β, z, hZ, ?_, ?_, CommonSourceLift.ae_law_paths π ν q P T hq (fun _ _ ↦ rfl) raw hcommon⟩
  · intro i t ht
    have hraw := (plans i t t ht ht).1.1
    change homogeneousMarginal (((ν i).toMeasure.map (fun y ↦ (P i t y, P i t y))).fst) = _ at hraw
    rw [Measure.fst_map_prodMk (hP i t) (hP i t)] at hraw
    apply Eq.trans _ hraw
    apply Measure.ext_of_lintegral
    intro f hf
    rw [lintegral_homogeneousMarginal _ hf, lintegral_homogeneousMarginal _ hf,
      lintegral_map (measurable_liftTest hf) (hZ i t), lintegral_map (measurable_liftTest hf) (hP i t)]
    exact CommonSourceLift.lintegral_homogeneous_pair hg P i t t (hq i) (hP i t) (hP i t)
      (fun p ↦ liftTest f p.1) ((measurable_liftTest hf).comp measurable_fst)
      (fun _ hr p _ ↦ liftTest_scale f hr p)
  · intro i
    have hr := (plans i 0 1 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).2
    change conePlanCost ((ν i).map (fun y ↦ (P i 0 y, P i 1 y))) = _ at hr
    rw [conePlanCost_map _ ((hP i 0).prodMk (hP i 1))] at hr
    have hm := CommonSourceLift.lintegral_homogeneous_pair hg P i 0 1 (hq i) (hP i 0) (hP i 1)
      (fun p ↦ PhysicalCone.cost p.1 p.2) PhysicalCone.measurable_cost (fun _ h p q' ↦ cost_scale h p q')
    have hcost : (∫⁻ l, PhysicalCone.cost (z i l 0) (z i l 1) ∂β.toMeasure) =
        ENNReal.ofReal (dist (γ i 0) (γ i 1) ^ 2) := hm.trans hr
    have hds : Measurable (fun l ↦ dist (z i l 0) (z i l 1) ^ 2) := by
      simpa only [PhysicalCone.dist_sq, Function.comp_def] using
        measurable_costSq.comp ((hZ i 0).prodMk (hZ i 1))
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall (fun _ ↦ sq_nonneg _)) hds.aestronglyMeasurable]
    simpa only [cost_eq_ofReal_dist_sq, ENNReal.toReal_ofReal (sq_nonneg _)] using congrArg ENNReal.toReal hcost

end LogEntropyTransport

end EVIPaper
