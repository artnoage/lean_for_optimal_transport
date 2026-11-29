module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.CalibratedGraphOptimality
public import EVIPaper.Found.G.QuadraticTestContact
public import EVIPaper.Found.M.CalibratedGraphDensity
import Mathlib.Tactic

/-! codex. The quadratic perturbation of a separated stationary measure, Appendix B,
Proposition B.5(3), on its original finite-dimensional physical domain. -/

@[expose] public section

namespace EVIPaper.QuadraticTest

open Real MeasureTheory Set Metric CalibratedGraph LogEntropyTransport
open scoped NNReal ENNReal

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem transport_start_distance (M : V →L[ℝ] V) (α : ℝ) (x y : V) :
    dist (transport M α 0 x y) y = arctan ‖M (y - x)‖ := by
  rw [transport_start, dist_comm, dist_eq_norm, sub_sub_cancel, norm_radialArctan]

private theorem sqrt_growth_mul_cos (M : V →L[ℝ] V) (α : ℝ) (x y : V) :
    √(growthSq M α 0 (y-x)) * cos (dist (transport M α 0 x y) y) = scale M α (y-x) := by
  rw [growthSq_start, sqrt_mul (sq_nonneg _), sqrt_sq (scale_pos M α _).le,
    transport_start_distance, cos_arctan]
  have h : 0 < √(1 + ‖M (y - x)‖ ^ 2) := by positivity
  field_simp

private theorem graph_integrand (M : V →L[ℝ] V) (α : ℝ) (x y : V) :
    (√(growthSq M α 0 (y-x))) ^ 2 + 1 - 2 * √(growthSq M α 0 (y-x)) *
      cos (min (dist (transport M α 0 x y) y) π) =
      (scale M α (y-x) - 1) ^ 2 + (scale M α (y-x)) ^ 2 * ‖M (y-x)‖ ^ 2 := by
  have hn : dist (transport M α 0 x y) y ≤ π := by
    rw [transport_start_distance]
    linarith [arctan_lt_pi_div_two ‖M (y-x)‖, pi_pos]
  rw [min_eq_left hn, mul_assoc 2, sqrt_growth_mul_cos,
    sq_sqrt (growthSq_pos M α (by simp : (0 : ℝ) ∈ Icc 0 1) _).le, growthSq_start]
  ring

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (m : Measure V) [m.IsAddHaarMeasure]

/-- The source weight of the quadratic perturbation is integrable on the closed ball. -/
theorem graphWeight_integrableOn (M : V →L[ℝ] V) (α c s : ℝ) (x : V) (r : ℝ) :
    IntegrableOn (fun y ↦ c * growthSq M α s (y-x)) (closedBall x r) m :=
  (continuous_const.mul ((continuous_growthSq M α s).comp (continuous_id.sub continuous_const))).continuousOn.integrableOn_compact
    (isCompact_closedBall x r)

/-- The finite measure induced by the time-s quadratic transport and squared cone growth. -/
noncomputable def graphMeasure (Ω : Set V) (M : V →L[ℝ] V) (α c s : ℝ) (x : V) (r : ℝ) :
    HKMeasure Ω :=
  weightedImageOn m Ω (closedBall x r) (transport M α s x)
    (fun y ↦ c * growthSq M α s (y-x)) (graphWeight_integrableOn m M α c s x r)

/-- At time one the quadratic graph measure is exactly the constant-density ball on Ω. -/
theorem graphMeasure_end_toMeasure {Ω : Set V} (hΩ : MeasurableSet Ω) (M : V →L[ℝ] V)
    (α c : ℝ) (x : V) (r : ℝ) :
    (graphMeasure m Ω M α c 1 x r).toFiniteMeasure.toMeasure =
      ENNReal.ofReal c • (m.comap (Subtype.val : Ω → V)).restrict (Subtype.val ⁻¹' closedBall x r) := by
  change (weightedImage m (closedBall x r) (transport M α 1 x) _).comap Subtype.val = _
  have he : transport M α 1 x = id := funext (transport_end M α x)
  rw [weightedImage, he, Measure.map_id]
  simp only [growthSq_end, mul_one, withDensity_const]
  rw [← (MeasurableEmbedding.subtype_coe hΩ).comap_restrict]
  ext S
  rw [comap_subtype_coe_apply hΩ, Measure.smul_apply, Measure.smul_apply,
    comap_subtype_coe_apply hΩ]

/-- The quadratic measures at time one and zero are linked by the intrinsic transport-growth map. -/
theorem graphMeasure_start_eq_transportGrowth {Ω : Set V} (hΩ : MeasurableSet Ω)
    (M : V →L[ℝ] V) (α c : ℝ) (hc : 0 ≤ c) (x : V) (r : ℝ)
    (hKΩ : closedBall x r ⊆ Ω) (F : Ω → Ω) (mF : Measurable F)
    (hF : ∀ y : Ω, (y : V) ∈ closedBall x r → (F y : V) = transport M α 0 x y) :
    transportGrowthMeasure (graphMeasure m Ω M α c 1 x r).toFiniteMeasure.toMeasure F
      (fun y : Ω ↦ (√(growthSq M α 0 ((y : V)-x))).toNNReal) =
        (graphMeasure m Ω M α c 0 x r).toFiniteMeasure.toMeasure := by
  have hT := (contDiff_transport M α (by simp : (0 : ℝ) ∈ Icc 0 1) x).continuous
  rw [graphMeasure_end_toMeasure m hΩ, transportGrowthMeasure]
  change _ = (weightedImage m (closedBall x r) (transport M α 0 x) _).comap Subtype.val
  rw [weightedImage_mul_comap_eq_subtype_map m hΩ measurableSet_closedBall hKΩ
    hT.measurable.aemeasurable F mF hF hc]
  congr 2
  funext y
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (sqrt_nonneg _),
    ← ENNReal.ofReal_pow (sqrt_nonneg _), sq_sqrt (growthSq_pos M α (by simp) _).le]

private theorem graphMeasure_cost_integral {Ω : Set V} (hΩ : MeasurableSet Ω)
    (M : V →L[ℝ] V) (α c : ℝ) (hc : 0 ≤ c) (x : V) (r : ℝ)
    (hKΩ : closedBall x r ⊆ Ω) (F : Ω → Ω)
    (hF : ∀ y : Ω, (y : V) ∈ closedBall x r → (F y : V) = transport M α 0 x y) :
    (∫ y : Ω, (√(growthSq M α 0 ((y : V) - x))) ^ 2 + 1 -
      2 * √(growthSq M α 0 ((y : V) - x)) * cos (min (dist (F y) y) π)
        ∂(graphMeasure m Ω M α c 1 x r).toFiniteMeasure.toMeasure) =
      c * ∫ y in closedBall x r, (scale M α (y-x) - 1) ^ 2 +
        (scale M α (y-x)) ^ 2 * ‖M (y-x)‖ ^ 2 ∂m := by
  rw [graphMeasure_end_toMeasure m hΩ, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul]
  congr 1
  let L := fun y : V ↦ (scale M α (y-x) - 1) ^ 2 + scale M α (y-x) ^ 2 * ‖M (y-x)‖ ^ 2
  have mK : MeasurableSet ((Subtype.val : Ω → V) ⁻¹' closedBall x r) :=
    measurableSet_closedBall.preimage measurable_subtype_coe
  calc
    _ = ∫ y in (Subtype.val : Ω → V) ⁻¹' closedBall x r, L y ∂(m.comap Subtype.val) := by
      apply setIntegral_congr_fun mK
      intro y hy
      change _ + 1 - _ * cos (min (dist (F y : V) (y : V)) π) = _
      rw [hF y hy]
      exact graph_integrand M α x y
    _ = _ := by
      rw [← (MeasurableEmbedding.subtype_coe hΩ).comap_restrict,
        integral_subtype_comap hΩ L, Measure.restrict_restrict hΩ, inter_eq_right.mpr hKΩ]

/-- codex. The calibrated moving graph is optimal across any strictly separated reservoir. -/
theorem graph_optimal_of_short_separation {Ω : Set V} (hΩ : IsClosed Ω) (o : Ω) (M : V →L[ℝ] V)
    (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1/4) (α c : ℝ) (hc : 0 ≤ c)
    (x : V) (r : ℝ) (hrπ : 9*r < 2*π) (hKΩ : closedBall x r ⊆ Ω)
    (hinj : InjOn (transport M α 0 x) (closedBall x r)) (F : Ω → Ω) (mF : Measurable F)
    (hF : ∀ y : Ω, (y : V) ∈ closedBall x r → (F y : V) = transport M α 0 x y)
    (η : FiniteMeasure Ω) (ε : ℝ≥0) (R : Set Ω) (mR : MeasurableSet R)
    (hη : ∀ᵐ y ∂η.toMeasure, y ∈ R)
    {L₀ : ℝ} (hL₀ : 0 < L₀) (hLπ : L₀ ≤ π/2)
    (hsepU : ∀ p : Ω, (p : V) ∈ transport M α 0 x '' closedBall x r →
      ∀ z ∈ R, L₀ ≤ dist p z)
    (hsepK : ∀ p : Ω, (p : V) ∈ closedBall x r → ∀ z ∈ R, L₀ ≤ dist p z)
    (hcal : ∀ u ∈ closedBall x r,
      cos L₀ < √(cos (dist (transport M α 0 x u) u) ^ 2 / scale M α (u-x)) ∧
      cos L₀ < √(scale M α (u-x))) :
    let ν := (graphMeasure m Ω M α c 0 x r).toFiniteMeasure
    let μ := (graphMeasure m Ω M α c 1 x r).toFiniteMeasure
    let w := fun y : Ω ↦ (√(growthSq M α 0 ((y : V)-x))).toNNReal
    AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ (calibratedGraphPlan η μ ε F w) ∧
    conePlanCost (calibratedGraphPlan η μ ε F w) = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ∧
    hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ^ 2 =
      (ε : ℝ) * c * (∫ y in closedBall x r, (scale M α (y-x) - 1) ^ 2 +
        (scale M α (y-x)) ^ 2 * ‖M (y-x)‖ ^ 2 ∂m) ∧
    ∀ q : FiniteMeasure (PhysicalCone Ω × PhysicalCone Ω),
      AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ q →
      conePlanCost q = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ →
      ∀ᵐ z ∂q.toMeasure, CalibratedGraphPair o R (Subtype.val ⁻¹' closedBall x r) F w z := by
  intro ν μ w
  let K := closedBall x r
  let T := transport M α 0 x
  let U := (Subtype.val : Ω → V) ⁻¹' (T '' K)
  let J := (Subtype.val : Ω → V) ⁻¹' K
  let p := fun y : V ↦ cos (dist (T y) y) ^ 2 / scale M α (y-x)
  let a := fun z : Ω ↦ imageDensity K T p (z : V)
  let b := fun y : Ω ↦ scale M α ((y : V)-x)
  have hT : Continuous T := (contDiff_transport M α (by simp) x).continuous
  have hp : Continuous p := ((continuous_cos.comp (hT.dist continuous_id)).pow 2).div
    ((contDiff_scale M α).continuous.comp (continuous_id.sub continuous_const))
    (fun _ ↦ (scale_pos M α _).ne')
  have mU : MeasurableSet U :=
    ((isCompact_closedBall x r).image_of_continuousOn hT.continuousOn).measurableSet.preimage
      measurable_subtype_coe
  have mJ : MeasurableSet J := measurableSet_closedBall.preimage measurable_subtype_coe
  have ma : Measurable a := (measurable_imageDensity (isCompact_closedBall x r)
    hT.continuousOn hinj hp.continuousOn).comp measurable_subtype_coe
  have mb : Measurable b := ((contDiff_scale M α).continuous.comp
    (continuous_subtype_val.sub continuous_const)).measurable
  have mw : Measurable w := (continuous_real_toNNReal.comp (((continuous_growthSq M α 0).comp
    (continuous_subtype_val.sub continuous_const)).sqrt)).measurable
  have ha (z : Ω) (v : V) (hv : v ∈ K) (hz : T v = (z : V)) : a z = p v := by
    change imageDensity K T p (z : V) = _
    rw [← hz, imageDensity_apply hinj hv]
  have pa (z : Ω) (hz : z ∈ U) : 0 < a z := by
    obtain ⟨v, hv, he⟩ := hz
    rw [ha z v hv he]
    have hs : 0 < cos (dist (T v) v) := by
      rw [show dist (T v) v = arctan ‖M (v-x)‖ from transport_start_distance M α x v]
      exact cos_arctan_pos _
    exact div_pos (sq_pos_of_pos hs) (scale_pos M α _)
  have dual (z : Ω) (hz : z ∈ U) (y : Ω) (hy : y ∈ J) :
      hopfLaxCos (dist z y) ^ 2 ≤ a z * b y ∧
      (hopfLaxCos (dist z y) ^ 2 = a z * b y ↔ z = F y) := by
    obtain ⟨v, hv, he⟩ := hz
    obtain ⟨_, hnear, hle, heq⟩ := cos_sq_transport_contact M hsymm hM α x hrπ v y hv hy
    have hd : dist z y = dist (T v) (y : V) := by rw [he]; rfl
    rw [ha z v hv he, hd, hopfLaxCos, min_eq_left hnear.le]
    refine ⟨hle, heq.trans ?_⟩
    constructor
    · intro h
      apply Subtype.ext
      rw [hF y hy, h, ← he]
    · intro h
      apply hinj hy hv
      calc
        T (y : V) = (F y : V) := (hF y hy).symm
        _ = (z : V) := congrArg Subtype.val h.symm
        _ = T v := he.symm
  have hmap : MapsTo F J U := fun y hy ↦ ⟨(y : V), hy, (hF y hy).symm⟩
  have hwval (y : Ω) : (w y : ℝ) = √(growthSq M α 0 ((y : V)-x)) :=
    Real.coe_toNNReal _ (sqrt_nonneg _)
  have hw (y : Ω) (hy : y ∈ J) : a (F y) * (w y : ℝ) ^ 2 = b y := by
    rw [ha (F y) y hy (hF y hy).symm, hwval]
    change (cos (dist (T y) (y : V)) ^ 2 / scale M α ((y : V)-x)) *
      (√(growthSq M α 0 ((y : V)-x))) ^ 2 = scale M α ((y : V)-x)
    rw [div_mul_eq_mul_div, ← mul_pow, mul_comm (cos _), sqrt_growth_mul_cos,
      sq, mul_div_cancel_right₀ _ (scale_pos M α _).ne']
  have hμ : ∀ᵐ y ∂μ.toMeasure, y ∈ J := by
    dsimp only [μ]
    rw [graphMeasure_end_toMeasure m hΩ.measurableSet]
    exact Measure.ae_smul_measure (ae_restrict_mem mJ) _
  have hpush : transportGrowthMeasure μ.toMeasure F w = ν.toMeasure :=
    graphMeasure_start_eq_transportGrowth m hΩ.measurableSet M α c hc x r hKΩ F mF hF
  have dU : ∀ p ∈ U, p ∉ R := fun p hp hR ↦ hL₀.not_ge (by simpa using hsepU p hp p hR)
  have dK : ∀ p ∈ J, p ∉ R := fun p hp hR ↦ hL₀.not_ge (by simpa using hsepK p hp p hR)
  have signed {d : ℝ} (hd : L₀ ≤ d) : cos (min d π) ≤ cos L₀ :=
    cos_le_cos_of_nonneg_of_le_pi hL₀.le (min_le_right _ _) (le_min hd (by linarith [pi_pos]))
  have sU (p₀ : Ω) (hp₀ : p₀ ∈ U) (z : Ω) (hz : z ∈ R) :
      cos (min (dist p₀ z) π) < √(a p₀) := by
    obtain ⟨y, hy, he⟩ := hp₀
    rw [ha p₀ y hy he]
    exact (signed (hsepU p₀ ⟨y, hy, he⟩ z hz)).trans_lt (hcal _ hy).1
  have sK (p₁ : Ω) (hp₁ : p₁ ∈ J) (z : Ω) (hz : z ∈ R) :
      cos (min (dist z p₁) π) < √(b p₁) := by
    rw [dist_comm z p₁]
    exact (signed (hsepK p₁ hp₁ z hz)).trans_lt (hcal _ hp₁).2
  obtain ⟨hopt, hcost, hplans⟩ := calibratedGraph_optimal_of_cross_slack o η μ ν ε mU mJ mR mF mw ma mb
    hη hμ hpush hmap pa (fun _ _ ↦ scale_pos M α _) dU dK sU sK
    (fun z hz y hy ↦ (dual z hz y hy).1) (fun z hz y hy ↦ (dual z hz y hy).2) hw
  refine ⟨calibratedGraphPlan_admissible η μ ν ε mF mw hpush, hopt, ?_, hplans⟩
  rw [hcost]
  simp only [hwval]
  rw [graphMeasure_cost_integral m hΩ.measurableSet M α c hc x r hKΩ F hF, mul_assoc]


omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in

/-- The angle cutoff makes the short-separation calibration automatic. -/
theorem strict_calibration_at_cutoff (M : V →L[ℝ] V) (α : ℝ) (x u : V) :
    cos (π / 2) < √(cos (dist (transport M α 0 x u) u) ^ 2 / scale M α (u - x)) ∧
      cos (π / 2) < √(scale M α (u - x)) := by
  rw [cos_pi_div_two, transport_start_distance, cos_arctan]
  have hs := scale_pos M α (u-x)
  exact ⟨Real.sqrt_pos.mpr (div_pos (sq_pos_of_pos (by positivity)) hs), Real.sqrt_pos.mpr hs⟩

/-- The projected unit-radius cone graph is an optimal plan. The quadratic distance equals
the explicit integral, and all optimal finite plans satisfy the same graph and reservoir
constraints up to the double apex. -/
theorem graph_optimal {Ω : Set V} (hΩ : IsClosed Ω) (o : Ω) (M : V →L[ℝ] V)
    (hsymm : M.toLinearMap.IsSymmetric) (hM : ‖M‖ ≤ 1/4) (α c : ℝ) (hc : 0 ≤ c)
    (x : V) (r : ℝ) (hrπ : 9*r < 2*π) (hKΩ : closedBall x r ⊆ Ω)
    (hinj : InjOn (transport M α 0 x) (closedBall x r)) (F : Ω → Ω) (mF : Measurable F)
    (hF : ∀ y : Ω, (y : V) ∈ closedBall x r → (F y : V) = transport M α 0 x y)
    (η : FiniteMeasure Ω) (ε : ℝ≥0) (R : Set Ω) (mR : MeasurableSet R)
    (hη : ∀ᵐ y ∂η.toMeasure, y ∈ R)
    (hsepU : ∀ p : Ω, (p : V) ∈ transport M α 0 x '' closedBall x r →
      ∀ z ∈ R, π/2 ≤ dist p z)
    (hsepK : ∀ p : Ω, (p : V) ∈ closedBall x r → ∀ z ∈ R, π/2 ≤ dist p z) :
    let ν := (graphMeasure m Ω M α c 0 x r).toFiniteMeasure
    let μ := (graphMeasure m Ω M α c 1 x r).toFiniteMeasure
    let w := fun y : Ω ↦ (√(growthSq M α 0 ((y : V)-x))).toNNReal
    AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ (calibratedGraphPlan η μ ε F w) ∧
    conePlanCost (calibratedGraphPlan η μ ε F w) = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ∧
    hkDistance ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ ^ 2 =
      (ε : ℝ) * c * (∫ y in closedBall x r, (scale M α (y-x) - 1) ^ 2 +
        (scale M α (y-x)) ^ 2 * ‖M (y-x)‖ ^ 2 ∂m) ∧
    ∀ q : FiniteMeasure (PhysicalCone Ω × PhysicalCone Ω),
      AdmissiblePlan ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ q →
      conePlanCost q = hkCostInf ⟨η + ε • ν⟩ ⟨η + ε • μ⟩ →
      ∀ᵐ z ∂q.toMeasure, CalibratedGraphPair o R (Subtype.val ⁻¹' closedBall x r) F w z := by
  exact graph_optimal_of_short_separation m hΩ o M hsymm hM α c hc x r hrπ hKΩ hinj F mF hF
    η ε R mR hη pi_div_two_pos le_rfl hsepU hsepK (fun u _ ↦ strict_calibration_at_cutoff M α x u)

end EVIPaper.QuadraticTest
