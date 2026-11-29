module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.OptimalTriple
public import EVIPaper.Found.E.ReactionGeodesic
public import Mathlib.MeasureTheory.Measure.Support

/-! Author: codex. Rigidity of every intermediate point of an HK geodesic
when every cross pair of carrier points is strictly beyond the angular cutoff. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory PhysicalCone Set
open scoped NNReal ENNReal

variable {X : Type*} [MetricSpace X]

private theorem radial_balance (p q : PhysicalCone X) (a b : ℝ≥0) (hab : (a : ℝ) + b = 1) :
    costSq (scale a p) q + (a : ℝ) * b * costSq p apex =
      (a : ℝ) * costSq p q + (b : ℝ) * costSq q apex := by
  have h := costSq_scale_two a 1 p q
  simp only [NNReal.coe_one, scale_one, mul_one, one_pow, one_mul] at h
  rw [costSq_apex_right, costSq_apex_right, show (b : ℝ) = 1 - a by linarith]
  linear_combination h

/-- Once an outer endpoint is the apex, the excess weighted cost is exactly the
squared distance from the radial interpolant. Its homogeneous tests are explicit. -/
private theorem apex_interpolant (p q r : PhysicalCone X) (a b : ℝ≥0)
    (hab : (a : ℝ) + b = 1) (h : p = apex ∨ r = apex) :
    ∃ k : PhysicalCone X,
      costSq k q + (a : ℝ) * b * costSq p r =
        (a : ℝ) * costSq p q + (b : ℝ) * costSq q r ∧
      ∀ f : X → ℝ≥0∞, liftTest f k = ENNReal.ofReal ((a : ℝ) ^ 2) * liftTest f p +
        ENNReal.ofReal ((b : ℝ) ^ 2) * liftTest f r := by
  rcases h with rfl | rfl
  · refine ⟨scale b r, ?_, fun f ↦ by simp [liftTest_scale f b.coe_nonneg]⟩
    have h' := radial_balance r q b a (by linarith)
    rw [costSq_comm r q, costSq_comm r apex, costSq_comm q apex] at h'
    linarith only [h']
  · exact ⟨scale a p, radial_balance p q a b hab, fun f ↦ by simp [liftTest_scale f a.coe_nonneg]⟩

variable [MeasurableSpace X]

private abbrev Triple (X : Type*) := (PhysicalCone X × PhysicalCone X) × PhysicalCone X

omit [MetricSpace X] in
private theorem left_test {Ω : Type*} [MeasurableSpace Ω] (γ : FiniteMeasure Ω)
    {m : Ω → PhysicalCone X × PhysicalCone X} (hm : Measurable m) {μ ν : HKMeasure X}
    (h : AdmissiblePlan μ ν (γ.map m)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(μ.toFiniteMeasure : Measure X) = ∫⁻ z, liftTest f (m z).1 ∂(γ : Measure Ω) := by
  rw [← h.1]
  change ∫⁻ x, f x ∂homogeneousMarginal (((γ : Measure Ω).map m).map Prod.fst) = _
  rw [Measure.map_map measurable_fst hm, lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) (measurable_fst.comp hm)]
  rfl

omit [MetricSpace X] in
private theorem right_test {Ω : Type*} [MeasurableSpace Ω] (γ : FiniteMeasure Ω)
    {m : Ω → PhysicalCone X × PhysicalCone X} (hm : Measurable m) {μ ν : HKMeasure X}
    (h : AdmissiblePlan μ ν (γ.map m)) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(ν.toFiniteMeasure : Measure X) = ∫⁻ z, liftTest f (m z).2 ∂(γ : Measure Ω) := by
  rw [← h.2]
  change ∫⁻ x, f x ∂homogeneousMarginal (((γ : Measure Ω).map m).map Prod.snd) = _
  rw [Measure.map_map measurable_snd hm, lintegral_homogeneousMarginal _ hf,
    lintegral_map (measurable_liftTest hf) (measurable_snd.comp hm)]
  rfl

variable [BorelSpace X] [SecondCountableTopology X]

/-- Weighted optimality forces equality in the radial cost inequality almost
everywhere, so the middle homogeneous marginal is determined by its two endpoints. -/
private theorem middle_eq_radialMixture {μ η ν : HKMeasure X} (γ : FiniteMeasure (Triple X))
    (h₀₁ : AdmissiblePlan μ η (FinitePlan.first γ))
    (h₁₂ : AdmissiblePlan η ν (γ.map (fun z ↦ (z.1.2, z.2))))
    (hae : ∀ᵐ z ∂(γ : Measure (Triple X)), z.1.1 = apex ∨ z.2 = apex)
    (a b : ℝ≥0) (hab : (a : ℝ) + b = 1)
    (hc : ENNReal.ofReal ((a : ℝ) * b) * conePlanCost (γ.map (fun z ↦ (z.1.1, z.2))) =
      ENNReal.ofReal a * conePlanCost (FinitePlan.first γ) +
      ENNReal.ofReal b * conePlanCost (γ.map (fun z ↦ (z.1.2, z.2)))) :
    η = HKMeasure.radialMixture μ ν a b := by
  have m₁₂ : Measurable (fun z : Triple X ↦ (z.1.2, z.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have m₀₂ : Measurable (fun z : Triple X ↦ (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  let F (z : Triple X) := ENNReal.ofReal ((a : ℝ) * b) * cost z.1.1 z.2
  let G (z : Triple X) := ENNReal.ofReal a * cost z.1.1 z.1.2 + ENNReal.ofReal b * cost z.1.2 z.2
  have hF : (∫⁻ z, F z ∂(γ : Measure (Triple X))) =
      ENNReal.ofReal ((a : ℝ) * b) * conePlanCost (γ.map (fun z ↦ (z.1.1, z.2))) := by
    rw [conePlanCost_map γ m₀₂]
    exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hG₀ : Measurable (fun z : Triple X ↦ ENNReal.ofReal a * cost z.1.1 z.1.2) :=
    measurable_const.mul (measurable_cost.comp measurable_fst)
  have hG₁ : Measurable (fun z : Triple X ↦ ENNReal.ofReal b * cost z.1.2 z.2) :=
    measurable_const.mul (measurable_cost.comp m₁₂)
  have hG : (∫⁻ z, G z ∂(γ : Measure (Triple X))) =
      ENNReal.ofReal a * conePlanCost (FinitePlan.first γ) +
      ENNReal.ofReal b * conePlanCost (γ.map (fun z ↦ (z.1.2, z.2))) := by
    simp only [G, lintegral_add_left hG₀, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      FinitePlan.first, conePlanCost_map γ measurable_fst, conePlanCost_map γ m₁₂]
  have hrealF (z : Triple X) : F z = ENNReal.ofReal ((a : ℝ) * b * costSq z.1.1 z.2) :=
    (ENNReal.ofReal_mul (mul_nonneg a.coe_nonneg b.coe_nonneg)).symm
  have hrealG (z : Triple X) : G z =
      ENNReal.ofReal ((a : ℝ) * costSq z.1.1 z.1.2 + (b : ℝ) * costSq z.1.2 z.2) := by
    rw [ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (costSq_nonneg _ _))
      (mul_nonneg b.coe_nonneg (costSq_nonneg _ _)), ENNReal.ofReal_mul a.coe_nonneg,
      ENNReal.ofReal_mul b.coe_nonneg]
    rfl
  have hle : F ≤ᵐ[(γ : Measure (Triple X))] G := by
    filter_upwards [hae] with z hz
    obtain ⟨k, he, -⟩ := apex_interpolant z.1.1 z.1.2 z.2 a b hab hz
    rw [hrealF, hrealG]
    exact ENNReal.ofReal_le_ofReal (by linarith only [he, costSq_nonneg k z.1.2])
  have hfin : (∫⁻ z, F z ∂(γ : Measure (Triple X))) ≠ ⊤ := by
    rw [hF]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (admissiblePlan_outer_of_adjacent h₀₁ h₁₂).cost_ne_top
  have heq := ae_eq_of_ae_le_of_lintegral_le hle hfin (hG₀.add hG₁).aemeasurable
    (hG.trans (hF.trans hc).symm).le
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral
  intro f hf
  change ∫⁻ x, f x ∂(η.toFiniteMeasure : Measure X) =
    ∫⁻ x, f x ∂(((a ^ 2) • μ.toFiniteMeasure + (b ^ 2) • ν.toFiniteMeasure : FiniteMeasure X) : Measure X)
  rw [FiniteMeasure.toMeasure_add, lintegral_add_measure, FiniteMeasure.toMeasure_smul,
    FiniteMeasure.toMeasure_smul, lintegral_smul_measure, lintegral_smul_measure,
    left_test γ measurable_fst h₀₁ hf, right_test γ m₁₂ h₁₂ hf, right_test γ measurable_fst h₀₁ hf]
  simp only [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_pow]
  have hm : Measurable (fun z : Triple X ↦ (a : ℝ≥0∞) ^ 2 * liftTest f z.1.1) :=
    measurable_const.mul ((measurable_liftTest hf).comp (measurable_fst.comp measurable_fst))
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top),
    ← lintegral_add_left hm]
  apply lintegral_congr_ae
  filter_upwards [hae, heq] with z hz he
  obtain ⟨k, hk, htest⟩ := apex_interpolant z.1.1 z.1.2 z.2 a b hab hz
  rw [hrealF, hrealG, ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (mul_nonneg a.coe_nonneg b.coe_nonneg) (costSq_nonneg _ _))
    (add_nonneg (mul_nonneg a.coe_nonneg (costSq_nonneg _ _))
      (mul_nonneg b.coe_nonneg (costSq_nonneg _ _)))] at he
  have hd : dist k z.1.2 ^ 2 = 0 := by rw [PhysicalCone.dist_sq]; linarith only [hk, he]
  have hpoint : z.1.2 = k := (dist_eq_zero.mp (sq_eq_zero_iff.mp hd)).symm
  simpa only [Function.comp_apply, hpoint, ENNReal.ofReal_pow a.coe_nonneg,
    ENNReal.ofReal_pow b.coe_nonneg, ENNReal.ofReal_coe_nnreal] using htest f

variable [CompleteSpace X]

/-- If the endpoint carriers are strictly separated pointwise, every HK geodesic
has the quadratic reaction formula on the unit interval, including zero endpoints. -/
theorem HKMeasure.eqOn_reactionCurve_of_strictly_separated {S F : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 < dist x y) {μ ν : HKMeasure X}
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0)
    {Γ : ℝ → HKMeasure X} (hΓ : Sec2.IsGeodesicBetween Γ μ ν) :
    EqOn Γ (reactionCurve μ ν) (Icc (0 : ℝ) 1) := by
  intro t ht
  let a := (1 - t).toNNReal
  let b := t.toNNReal
  have ha : (a : ℝ) = 1 - t := Real.coe_toNNReal _ (sub_nonneg.mpr ht.2)
  have hb : (b : ℝ) = t := Real.coe_toNNReal _ ht.1
  have hab : (a : ℝ) + b = 1 := by rw [ha, hb]; ring
  have h₀ : hkDistance μ (Γ t) = (b : ℝ) * hkDistance μ ν := by
    simpa only [hΓ.2.1, hΓ.2.2, dist_eq_hkDistance, hb] using hΓ.1.dist_zero_left ht
  have h₁ : hkDistance (Γ t) ν = (a : ℝ) * hkDistance μ ν := by
    simpa only [hΓ.2.1, hΓ.2.2, dist_eq_hkDistance, ha] using hΓ.1.dist_one_right ht
  obtain ⟨γ, hA, hB, cA, cB, cO⟩ := exists_optimal_coneTriple
    (show hkDistance μ (Γ t) + hkDistance (Γ t) ν = hkDistance μ ν by
      rw [h₀, h₁, ← add_mul, add_comm, hab, one_mul])
  have houter := (admissiblePlan_outer_of_adjacent hA hB).ae_apex_of_strictly_separated cO hsep hμ hν
  have mo : Measurable (fun z : Triple X ↦ (z.1.1, z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  apply middle_eq_radialMixture γ hA hB (ae_of_ae_map mo.aemeasurable houter) a b hab
  rw [cA, cB, cO, ← hkDistance_sq, ← hkDistance_sq, ← hkDistance_sq, h₀, h₁,
    ← ENNReal.ofReal_mul (mul_nonneg a.coe_nonneg b.coe_nonneg),
    ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sq_nonneg _)) (mul_nonneg b.coe_nonneg (sq_nonneg _))]
  congr 1
  rw [ha, hb]
  ring

/-- Endpoint distance and existence on arbitrary carriers, including the critical angle.
The proof by antigravity established this extension by closure. Here measurable subsets also serve the strict case. -/
theorem HKMeasure.reaction_of_separated_carriers {S F : Set X}
    (hsep : ∀ x ∈ S, ∀ y ∈ F, Real.pi / 2 ≤ dist x y) (μ ν : HKMeasure X)
    (hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0) (hν : (ν.toFiniteMeasure : Measure X) Fᶜ = 0) :
    hkDistance μ ν ^ 2 =
      ((μ.toFiniteMeasure : Measure X) univ).toReal + ((ν.toFiniteMeasure : Measure X) univ).toReal ∧
      Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν := by
  obtain ⟨T, hTS, hT, hμT⟩ := exists_measurable_carrier_subset _ hμ
  obtain ⟨U, hUF, hU, hνU⟩ := exists_measurable_carrier_subset _ hν
  have hd := hkDistance_sq_of_separated hT hU (fun x hx y hy ↦ hsep x (hTS hx) y (hUF hy)) μ ν hμT hνU
  exact ⟨hd, isGeodesicBetween_reactionCurve_of_sq μ ν hd⟩

/-- Lemma 3.10 for the actual supports, including measures of mass zero. -/
theorem HKMeasure.reaction_of_strictly_separated_supports (μ ν : HKMeasure X)
    (hsep : ∀ x ∈ (μ.toFiniteMeasure : Measure X).support, ∀ y ∈ (ν.toFiniteMeasure : Measure X).support,
      Real.pi / 2 < dist x y) :
    hkDistance μ ν ^ 2 =
      ((μ.toFiniteMeasure : Measure X) univ).toReal + ((ν.toFiniteMeasure : Measure X) univ).toReal ∧
    Sec2.IsGeodesicBetween (reactionCurve μ ν) μ ν ∧
    ∀ Γ : ℝ → HKMeasure X, Sec2.IsGeodesicBetween Γ μ ν → EqOn Γ (reactionCurve μ ν) (Icc (0 : ℝ) 1) := by
  have hμ := (μ.toFiniteMeasure : Measure X).measure_compl_support
  have hν := (ν.toFiniteMeasure : Measure X).measure_compl_support
  obtain ⟨hd, hg⟩ := reaction_of_separated_carriers (fun x hx y hy ↦ (hsep x hx y hy).le) μ ν hμ hν
  exact ⟨hd, hg, fun _ hΓ ↦ eqOn_reactionCurve_of_strictly_separated hsep hμ hν hΓ⟩

end EVIPaper
