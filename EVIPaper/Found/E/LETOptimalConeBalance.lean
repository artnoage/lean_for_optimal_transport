module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETOptimalDensities
public import EVIPaper.Found.E.RelaxedCompletion
public import EVIPaper.Found.E.WeakDuality
public import EVIPaper.Found.M.ConeTestIntegrals

/-! Author: codex. Equality in the density bound for any optimal physical cone
plan and any ordinary LET minimizer with the same prescribed endpoints. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory PhysicalCone Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- The cone radius times the square root of the marginal density at its base.
At the apex the radius gives zero for every choice of the default base point. -/
noncomputable def weightedSqrtDensity (o : X) (m μ : Measure X) (p : PhysicalCone X) : ℝ :=
  radius p * Real.sqrt (m.rnDeriv μ (baseWithDefault o p)).toReal

private theorem linearTest_sqrt_density (o : X) (m μ : Measure X) :
    linearTest (fun x ↦ Real.sqrt (m.rnDeriv μ x).toReal) = weightedSqrtDensity o m μ := by
  funext p
  rcases p with ⟨u | p⟩ <;> simp [weightedSqrtDensity, linearTest, radius, baseWithDefault]

private theorem integral_weightedSqrtDensity_sq (o : X) (i : Fin 2)
    (α : FiniteMeasure (PhysicalCone X × PhysicalCone X)) {μ m : Measure X}
    [IsFiniteMeasure m] [IsFiniteMeasure μ] (hμ : homogeneousMarginalAt i α = μ) (hac : m ≪ μ) :
    let w := fun z ↦ weightedSqrtDensity o m μ (ConePair.coord i z)
    Integrable (fun z ↦ w z ^ 2) α.toMeasure ∧
      (∫ z, w z ^ 2 ∂α.toMeasure) = m.real univ := by
  intro w
  let f := fun x ↦ Real.sqrt (m.rnDeriv μ x).toReal
  have hf : Measurable f := Real.continuous_sqrt.measurable.comp (Measure.measurable_rnDeriv m μ).ennreal_toReal
  have hw : Measurable w := by
    change Measurable (weightedSqrtDensity o m μ ∘ ConePair.coord i)
    rw [← linearTest_sqrt_density]
    exact (measurable_linearTest hf).comp (ConePair.measurable_coord i)
  have hm : (∫⁻ z, ENNReal.ofReal (w z ^ 2) ∂α.toMeasure) = m univ := by
    calc
      _ = ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ := by
        simpa only [hμ, f, linearTest_sqrt_density o m μ, w] using lintegral_coord_linearTest_sq i α hf
      _ = ∫⁻ x, m.rnDeriv μ x ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [Measure.rnDeriv_lt_top m μ] with x hx
        exact (congrArg ENNReal.ofReal (Real.sq_sqrt ENNReal.toReal_nonneg)).trans (ENNReal.ofReal_toReal hx.ne)
      _ = _ := Measure.lintegral_rnDeriv hac
  have hn : 0 ≤ᵐ[α.toMeasure] fun z ↦ w z ^ 2 := .of_forall fun _ ↦ sq_nonneg _
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable (hw.pow_const 2).aestronglyMeasurable hn).mp
    (hm.trans_ne (measure_ne_top _ _)), by
      rw [integral_eq_lintegral_of_nonneg_ae hn (hw.pow_const 2).aestronglyMeasurable, hm, measureReal_def]⟩

variable [PseudoMetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ ν : FiniteMeasure X} {α : FiniteMeasure (PhysicalCone X × PhysicalCone X)}

private theorem ae_physicalInteraction_le_product (o : X) (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (η : OrdinaryPlan μ ν) (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂α.toMeasure, physicalInteraction z ≤
      2 * weightedSqrtDensity o η.1.toMeasure.fst μ z.1 * weightedSqrtDensity o η.1.toMeasure.snd ν z.2 := by
  obtain ⟨A, B, hA, hB, hμ, hν, hrect⟩ := exists_conull_rnDeriv_product_of_minimizes η hmin
  have carrier {S : Set X} {p : PhysicalCone X} (hr : radius p ≠ 0)
      (hp : ∀ q : X × Ioi (0 : ℝ), p = positive q → q.1 ∈ S) : baseWithDefault o p ∈ S := by
    rcases p with ⟨u | q⟩
    · exact (hr rfl).elim
    · exact hp q rfl
  filter_upwards [ae_positive_mem_of_homogeneousMarginalAt hA 0 α (hα.1 ▸ hμ),
    ae_positive_mem_of_homogeneousMarginalAt hB 1 α (hα.2 ▸ hν)] with z hz₀ hz₁
  rw [show physicalInteraction z = _ from physicalInteraction_eq_cos o z.1 z.2]
  by_cases hr : radius z.1 = 0
  · simp [weightedSqrtDensity, hr]
  by_cases hq : radius z.2 = 0
  · simp [weightedSqrtDensity, hq]
  let d := dist (baseWithDefault o z.1) (baseWithDefault o z.2)
  have hc : Real.cos (min d Real.pi) ≤ hopfLaxCos d :=
    Real.cos_le_cos_of_nonneg_of_le_pi (le_min dist_nonneg (by positivity)) (min_le_right _ _)
      (min_le_min_left _ (by linarith [Real.pi_pos]))
  have h := hc.trans (Real.le_sqrt_of_sq_le (hrect _ (carrier hr hz₀) _ (carrier hq hz₁)))
  rw [Real.sqrt_mul ENNReal.toReal_nonneg] at h
  have hprod := mul_le_mul_of_nonneg_left h (mul_nonneg (radius_nonneg z.1) (radius_nonneg z.2))
  dsimp only [d] at hprod
  dsimp only [weightedSqrtDensity]
  linarith only [hprod]

/-- For any exact optimal admissible physical plan and any ordinary LET minimizer,
the two density-weighted radii agree almost everywhere. Their product is half the
signed physical interaction, including on pairs with an apex endpoint. -/
theorem ae_weightedSqrtDensity_balance_of_optimal (o : X) (hα : AdmissiblePlan ⟨μ⟩ ⟨ν⟩ α)
    (hcost : conePlanCost α = hkCostInf ⟨μ⟩ ⟨ν⟩) (η : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν η.1 ≤ objective μ ν π.1) :
    ∀ᵐ z ∂α.toMeasure,
      weightedSqrtDensity o η.1.toMeasure.fst μ z.1 = weightedSqrtDensity o η.1.toMeasure.snd ν z.2 ∧
      weightedSqrtDensity o η.1.toMeasure.fst μ z.1 * weightedSqrtDensity o η.1.toMeasure.snd ν z.2 =
        physicalInteraction z / 2 := by
  let w₀ := fun z : PhysicalCone X × PhysicalCone X ↦ weightedSqrtDensity o η.1.toMeasure.fst μ z.1
  let w₁ := fun z : PhysicalCone X × PhysicalCone X ↦ weightedSqrtDensity o η.1.toMeasure.snd ν z.2
  obtain ⟨i₀, h₀⟩ := integral_weightedSqrtDensity_sq o 0 α hα.1 η.2.1
  obtain ⟨i₁, h₁⟩ := integral_weightedSqrtDensity_sq o 1 α hα.2 η.2.2
  change Integrable (fun z ↦ w₀ z ^ 2) α.toMeasure at i₀
  change Integrable (fun z ↦ w₁ z ^ 2) α.toMeasure at i₁
  change (∫ z, w₀ z ^ 2 ∂α.toMeasure) = η.1.toMeasure.fst.real univ at h₀
  change (∫ z, w₁ z ^ 2 ∂α.toMeasure) = η.1.toMeasure.snd.real univ at h₁
  obtain ⟨hi, _, hmass⟩ := relaxedConeCost_add_integral_physicalInteraction hα.1.le hα.2.le
  have hint : (∫ z, physicalInteraction z ∂α.toMeasure) = 2 * η.1.toMeasure.real univ := by
    rw [relaxedConeCost_of_admissible hα, hcost, ← hkDistance_sq, ENNReal.toReal_ofReal (sq_nonneg _)] at hmass
    exact add_left_cancel (hmass.trans (hkDistance_sq_add_twice_mass_of_minimizes η hmin).symm)
  have hab : ∀ᵐ z ∂α.toMeasure, physicalInteraction z ≤ 2 * w₀ z * w₁ z :=
    ae_physicalInteraction_le_product o hα η hmin
  let F := fun z ↦ w₀ z ^ 2 + w₁ z ^ 2 - physicalInteraction z
  have hn : 0 ≤ᵐ[α.toMeasure] F := hab.mono fun z hz ↦ by
    dsimp [F]
    nlinarith only [hz, sq_nonneg (w₀ z - w₁ z)]
  have hzero : ∫ z, F z ∂α.toMeasure = 0 := by
    dsimp only [F]
    have isum : Integrable (fun z ↦ w₀ z ^ 2 + w₁ z ^ 2) α.toMeasure := i₀.add i₁
    rw [integral_sub isum hi, integral_add i₀ i₁, h₀, h₁, hint]
    simp only [measureReal_def, Measure.fst_univ, Measure.snd_univ]
    ring
  have heq := (integral_eq_zero_iff_of_nonneg_ae hn ((i₀.add i₁).sub hi)).mp hzero
  filter_upwards [hab, heq] with z hab hz
  change w₀ z ^ 2 + w₁ z ^ 2 - physicalInteraction z = 0 at hz
  have hdiff : (w₀ z - w₁ z) ^ 2 = 0 := by nlinarith only [hz, hab, sq_nonneg (w₀ z - w₁ z)]
  exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hdiff), by change w₀ z * w₁ z = _; nlinarith only [hz, hdiff]⟩

end EVIPaper.LogEntropyTransport
