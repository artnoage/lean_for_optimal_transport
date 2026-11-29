module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.LETConullProduct
public import EVIPaper.Found.E.LETFarSupport
public import EVIPaper.Found.E.LETOptimizerContact
public import EVIPaper.Found.E.LETRectangleVariation

/-! codex. The full-measure formulation of the ordinary LET optimality conditions:
two Borel endpoint sets, strict positivity on the near part, and vanishing on the
far part. All conclusions concern the canonical marginal Radon–Nikodym derivatives. -/

@[expose] public section

namespace EVIPaper.LogEntropyTransport

open MeasureTheory Set
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X] [BorelSpace X]
  [SecondCountableTopology X] {μ ν : FiniteMeasure X}

/-- A Borel set on which the marginal density has its specified values.
The set has full mass for the endpoint and lies in its topological support. -/
structure IsEndpointDensitySet (μ ν m : Measure X) (A : Set X) : Prop where
  measurableSet : MeasurableSet A
  conull : μ Aᶜ = 0
  subset_support : A ⊆ μ.support
  finite : ∀ x ∈ A, m.rnDeriv μ x ≠ ⊤
  pos_near : ∀ x ∈ A, x ∈ activeSupport μ ν → 0 < m.rnDeriv μ x
  zero_far : ∀ x ∈ A, x ∈ farSupport μ ν → m.rnDeriv μ x = 0

/-- First variation against positive-mass rectangles gives a pointwise bound on
a product of Borel conull sets for every ordinary minimizer. -/
theorem exists_conull_rnDeriv_product_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∃ S T, MeasurableSet S ∧ MeasurableSet T ∧ μ.toMeasure Sᶜ = 0 ∧ ν.toMeasure Tᶜ = 0 ∧
      ∀ x ∈ S, ∀ y ∈ T, hopfLaxCos (dist x y) ^ 2 ≤
        (γ.1.toMeasure.fst.rnDeriv μ x).toReal * (γ.1.toMeasure.snd.rnDeriv ν y).toReal :=
  exists_conull_cos_sq_le_mul_of_rectangles μ ν
    (Measure.measurable_rnDeriv _ _).ennreal_toReal (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ _ hS hT hs ht _ _ _ hp hq hr hπ ↦
      cos_sq_le_mul_of_minimizes_on_rectangle γ hmin hS hT hs ht hp hq hr hπ)

/-- Corrected (2.42). The product inequality holds at every pair in the same
two sets on which finiteness, near positivity and far vanishing hold. -/
theorem exists_optimal_density_sets (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    ∃ A B, IsEndpointDensitySet μ ν γ.1.toMeasure.fst A ∧
      IsEndpointDensitySet ν μ γ.1.toMeasure.snd B ∧
      (∀ x ∈ A, ∀ y ∈ B, ENNReal.ofReal (hopfLaxCos (dist x y) ^ 2) ≤
        γ.1.toMeasure.fst.rnDeriv μ x * γ.1.toMeasure.snd.rnDeriv ν y) ∧
      ∀ᵐ z ∂γ.1.toMeasure, z.1 ∈ A ∧ z.2 ∈ B ∧
        γ.1.toMeasure.fst.rnDeriv μ z.1 * γ.1.toMeasure.snd.rnDeriv ν z.2 =
          ENNReal.ofReal (hopfLaxCos (dist z.1 z.2) ^ 2) := by
  let m := γ.1.toMeasure.fst
  let n := γ.1.toMeasure.snd
  let f := m.rnDeriv μ
  let g := n.rnDeriv ν
  have mf := Measure.measurable_rnDeriv m μ
  have mg := Measure.measurable_rnDeriv n ν
  obtain ⟨S,T,hS,hT,hs,ht,_,_,_,_,hle⟩ :=
    exists_conull_finite_ennreal_cos_sq_le_mul_of_toReal μ ν mf mg
      ((Measure.rnDeriv_lt_top m μ).mono fun _ h ↦ h.ne)
      ((Measure.rnDeriv_lt_top n ν).mono fun _ h ↦ h.ne)
      (exists_conull_rnDeriv_product_of_minimizes γ hmin)
  obtain ⟨fs,ft⟩ := marginals_null_farSupport_of_objective_ne_top
    (objective_ne_top_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).1 hmin))
  let A := densitySupportSet μ ν S f
  let B := densitySupportSet ν μ T g
  have hA : ∀ᵐ x ∂μ.toMeasure, x ∈ A := ae_mem_densitySupportSet hs mf
    (Measure.withDensity_rnDeriv_eq m μ γ.2.1) fs
  have hB : ∀ᵐ y ∂ν.toMeasure, y ∈ B := ae_mem_densitySupportSet ht mg
    (Measure.withDensity_rnDeriv_eq n ν γ.2.2) ft
  obtain ⟨pa,pb⟩ := density_pos_on_activeSupport_of_rectangle (μ := μ.toMeasure)
    (ν := ν.toMeasure) hs ht hle
  refine ⟨A,B,⟨measurableSet_densitySupportSet μ ν hS mf, hA, fun _ h ↦ h.2.1,
    fun _ h ↦ h.2.2.1.ne, fun x h ↦ pa x h.1, fun _ h ↦ h.2.2.2⟩,
    ⟨measurableSet_densitySupportSet ν μ hT mg, hB, fun _ h ↦ h.2.1,
    fun _ h ↦ h.2.2.1.ne, fun y h ↦ pb y h.1, fun _ h ↦ h.2.2.2⟩,
    fun x hx y hy ↦ hle x hx.1 y hy.1, ?_⟩
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable (γ.2.1.ae_le hA),
    ae_of_ae_map measurable_snd.aemeasurable (γ.2.2.ae_le hB),
    ae_rnDeriv_mul_eq_cos_sq_of_minimizes γ hmin] with z hx hy hz using ⟨hx,hy,hz⟩

/-- Each optimal marginal is mutually absolutely continuous with the near
restriction of its own endpoint, including zero endpoints and the angular cutoff. -/
theorem marginals_equivalent_activeSupport_of_minimizes (γ : OrdinaryPlan μ ν)
    (hmin : ∀ π : OrdinaryPlan μ ν, objective μ ν γ.1 ≤ objective μ ν π.1) :
    (γ.1.toMeasure.fst ≪ μ.toMeasure.restrict (activeSupport μ ν) ∧
      μ.toMeasure.restrict (activeSupport μ ν) ≪ γ.1.toMeasure.fst) ∧
    (γ.1.toMeasure.snd ≪ ν.toMeasure.restrict (activeSupport ν μ) ∧
      ν.toMeasure.restrict (activeSupport ν μ) ≪ γ.1.toMeasure.snd) := by
  obtain ⟨_, _, hA, hB, hle, _⟩ := exists_optimal_density_sets γ hmin
  obtain ⟨ha,hb⟩ := marginals_ac_activeSupport_of_minimizes ((minimizes_on_ordinaryPlans_iff γ).1 hmin)
  obtain ⟨hc,hd⟩ := activeSupport_ac_marginals_of_rectangle (Measure.measurable_rnDeriv _ _)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ γ.2.1)
    (Measure.withDensity_rnDeriv_eq _ _ γ.2.2) hA.conull hB.conull hle
  exact ⟨⟨ha,hc⟩, ⟨hb,hd⟩⟩

end EVIPaper.LogEntropyTransport
