module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.HKGeodesicEnergy
public import EVIPaper.Found.E.HopfLaxCharacteristicConfinement
public import EVIPaper.Found.E.HopfLaxPhysicalCharacteristic
public import EVIPaper.Found.G.PhysicalConePotential
public import EVIPaper.Found.R.PotentialEnergy
public import EVIPaper.Sec4.ConfinedPowerCoercivity
public import EVIPaper.Sec3.ReactionObstruction
public import EVIPaper.Inst.Sec2.HKMeasure
import Mathlib.Tactic

/-!
# Confined negative-power energies on HK measures

E6, Lemma 3.1. The conclusions cover measure-level Young coercivity, uniqueness of the equilibrium, and strong geodesic convexity for the admissible dimensions and exponents.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.PhysicalCone
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-- `[on actual measures]` Effective domain characterisation: `μ ∈ dom (potentialEnergy V)` iff
`V` is integrable against `μ`. -/
theorem mem_dom_potentialEnergy_iff {X : Type*} [MeasurableSpace X] (V : X → ℝ) (μ : HKMeasure X) :
    μ ∈ dom (potentialEnergy V) ↔ Integrable V (μ.toFiniteMeasure : Measure X) := by
  change potentialEnergy V μ < ⊤ ↔ Integrable V (μ.toFiniteMeasure : Measure X)
  unfold potentialEnergy
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ EReal.coe_lt_top _⟩
  · exact ⟨fun hlt ↦ (lt_irrefl _ hlt).elim, fun hi ↦ (h hi).elim⟩

/-- `[on actual measures]` **Lemma 3.1(2) on actual `HKMeasure E` (on any convex subset `S ⊆ U`).**
Let `E` be a finite-dimensional real inner product space, `S ⊆ U` with `S` convex and `U` open,
`V : E → ℝ` `C²` on `U` with `ConeHessianLowerBound S V lam`. Along EVERY canonical `HK` geodesic
`γ : ℝ → HKMeasure E` whose endpoints are carried by `S` and satisfy `Integrable V (γ 0)` and
`Integrable V (γ 1)`, every interior point `γ t` (`t ∈ [0, 1]`) automatically has `Integrable V (γ t)`
and obeys the exact `λ`-convexity inequality
`∫ V d(γ t) ≤ (1 - t) ∫ V d(γ 0) + t ∫ V d(γ 1) - (lam / 2) t (1 - t) dist(γ 0, γ 1)²`. -/
theorem potentialEnergy_endpointInequality_of_coneHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S U : Set E} (hS : Convex ℝ S) (hU : IsOpen U) (hSU : S ⊆ U)
    {V : E → ℝ} {lam : ℝ} (hV : ContDiffOn ℝ 2 V U) (hH : ConeHessianLowerBound S V lam)
    {γ : ℝ → HKMeasure E} (hγ : IsGeodesic γ)
    (h0S : ∀ᵐ y ∂(γ 0).toFiniteMeasure.toMeasure, y ∈ S)
    (h1S : ∀ᵐ y ∂(γ 1).toFiniteMeasure.toMeasure, y ∈ S)
    (hI0 : Integrable V (γ 0).toFiniteMeasure.toMeasure)
    (hI1 : Integrable V (γ 1).toFiniteMeasure.toMeasure)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Integrable V (γ t).toFiniteMeasure.toMeasure ∧
      ∫ x, V x ∂(γ t).toFiniteMeasure.toMeasure ≤
        (1 - t) * ∫ x, V x ∂(γ 0).toFiniteMeasure.toMeasure +
          t * ∫ x, V x ∂(γ 1).toFiniteMeasure.toMeasure -
          lam / 2 * t * (1 - t) * dist (γ 0) (γ 1) ^ 2 := by
  rcases ht.1.eq_or_lt with rfl | ht0
  · simpa using hI0
  rcases ht.2.eq_or_lt with rfl | ht1
  · simpa using hI1
  obtain ⟨f, g, hpair, _, _⟩ := LogEntropyTransport.exists_tightOptimalDualPair
    (γ 0).toFiniteMeasure (γ 1).toFiniteMeasure zero_lt_one
  let u : E → EReal := fun y ↦ dualSourcePotential 1 (f y)
  obtain ⟨Y, _, hYnull, hY⟩ :=
    CharacteristicConfinement.exists_confined_labels hpair hγ ht0 ht1 hS h0S h1S
  have hY_ae : ∀ᵐ x ∂(γ t).toFiniteMeasure.toMeasure, x ∈ Y := by
    rw [ae_iff]
    exact hYnull
  let P0 : E → ℝ := fun x ↦
    hopfLaxCharacteristicGrowth t 0 u x ^ 2 * V (hopfLaxCharacteristicMap t 0 u x)
  let P1 : E → ℝ := fun x ↦
    hopfLaxCharacteristicGrowth t 1 u x ^ 2 * V (hopfLaxCharacteristicMap t 1 u x)
  let Spd : E → ℝ := fun x ↦
    4 * (forwardHopfLax t u x).toReal ^ 2 + ‖hopfLaxContactGradient t u x‖ ^ 2
  obtain ⟨hP0_int, hP0_eq⟩ := hpair.integral_characteristic_growth hγ ht0 ht1
    (left_mem_Icc.mpr zero_le_one) hI0
  change Integrable P0 (γ t).toFiniteMeasure.toMeasure at hP0_int
  change ∫ x, P0 x ∂(γ t).toFiniteMeasure.toMeasure =
    ∫ y, V y ∂(γ 0).toFiniteMeasure.toMeasure at hP0_eq
  obtain ⟨hP1_int, hP1_eq⟩ := hpair.integral_characteristic_growth hγ ht0 ht1
    (right_mem_Icc.mpr zero_le_one) hI1
  change Integrable P1 (γ t).toFiniteMeasure.toMeasure at hP1_int
  change ∫ x, P1 x ∂(γ t).toFiniteMeasure.toMeasure =
    ∫ y, V y ∂(γ 1).toFiniteMeasure.toMeasure at hP1_eq
  have hSpd_int : Integrable Spd (γ t).toFiniteMeasure.toMeasure :=
    integrable_hopfLaxCharacteristicEnergy ht0 ht1
      (fun x ↦ LogEntropyTransport.half_floor_le_dualSourcePotential_one (f x)) (γ t)
  have hSpd_eq : ∫ x, Spd x ∂(γ t).toFiniteMeasure.toMeasure = dist (γ 0) (γ 1) ^ 2 :=
    hpair.integral_characteristic_speed hγ ht0 ht1
  have hpoint :
      ∀ᵐ x ∂(γ t).toFiniteMeasure.toMeasure,
        x ∈ S ∧ lam / 2 ≤ V x ∧
          V x ≤ (1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x := by
    filter_upwards [hY_ae, hpair.ae_characteristicConePoint_isGeodesic hγ ht0 ht1] with x hxY hxG
    have hmem_S : ∀ r ∈ Icc (0 : ℝ) 1,
        0 < hopfLaxCharacteristicGrowth t r u x → hopfLaxCharacteristicMap t r u x ∈ S := by
      intro r hr hpos
      obtain ⟨q, hq⟩ := (hY x hxY).2 r hr
      have hq' : PhysicalCone.subtypeInclusion q = hopfLaxCharacteristicConePoint t r u x := hq
      have hpos' : 0 < radius (hopfLaxCharacteristicConePoint t r u x) := by
        simpa only [radius_hopfLaxCharacteristicConePoint] using hpos
      have hbase := baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x hpos
      rw [← hbase]
      change baseWithDefault (0 : E) (hopfLaxCharacteristicConePoint t r u x) ∈ S
      rw [← hq']
      rcases q with ⟨u' | ⟨⟨y, hyS⟩, ry⟩⟩
      · cases u'
        rw [← hq'] at hpos'
        simp [PhysicalCone.radius, PhysicalCone.subtypeInclusion] at hpos'
      · exact hyS
    have hx_in_S : x ∈ S := by
      have h1 := hmem_S t ht (by simp)
      simpa using h1
    have hV_ge : lam / 2 ≤ V x := by
      have := hH.two_mul_ge hx_in_S
      linarith
    have h0_mem : 0 < radius (hopfLaxCharacteristicConePoint t 0 u x) →
        baseWithDefault (0 : E) (hopfLaxCharacteristicConePoint t 0 u x) ∈ S := by
      intro hpos
      rw [radius_hopfLaxCharacteristicConePoint] at hpos
      rw [baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x hpos]
      exact hmem_S 0 (left_mem_Icc.mpr zero_le_one) hpos
    have h1_mem : 0 < radius (hopfLaxCharacteristicConePoint t 1 u x) →
        baseWithDefault (0 : E) (hopfLaxCharacteristicConePoint t 1 u x) ∈ S := by
      intro hpos
      rw [radius_hopfLaxCharacteristicConePoint] at hpos
      rw [baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x hpos]
      exact hmem_S 1 (right_mem_Icc.mpr zero_le_one) hpos
    have hconv := physicalCone_potential_geodesic_convex (0 : E) hS hU hSU hV hH
      hxG.1 h0_mem h1_mem ht
    have heval (r : ℝ) :
        radius (hopfLaxCharacteristicConePoint t r u x) ^ 2 *
            V (baseWithDefault (0 : E) (hopfLaxCharacteristicConePoint t r u x)) =
          hopfLaxCharacteristicGrowth t r u x ^ 2 * V (hopfLaxCharacteristicMap t r u x) := by
      rw [radius_hopfLaxCharacteristicConePoint]
      rcases (hopfLaxCharGrowth_nonneg (r - t) (forwardHopfLax t u x).toReal
        (hopfLaxContactGradient t u x)).eq_or_lt with h0 | hpos
      · change 0 = hopfLaxCharacteristicGrowth t r u x at h0
        rw [← h0]
        simp
      · rw [baseWithDefault_hopfLaxCharacteristicConePoint (0 : E) x hpos]
    rw [heval t, heval 0, heval 1, hxG.2, hopfLaxCharacteristicGrowth_self,
      hopfLaxCharacteristicMap_self] at hconv
    refine ⟨hx_in_S, hV_ge, ?_⟩
    simpa [P0, P1, Spd] using hconv
  have hP01_int : Integrable (fun x ↦ (1 - t) * P0 x + t * P1 x) (γ t).toFiniteMeasure.toMeasure :=
    (hP0_int.const_mul (1 - t)).add (hP1_int.const_mul t)
  have hRHS_int :
      Integrable (fun x ↦ (1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x)
        (γ t).toFiniteMeasure.toMeasure :=
    hP01_int.sub (hSpd_int.const_mul _)
  have hV_aemeas : AEStronglyMeasurable V (γ t).toFiniteMeasure.toMeasure := by
    have hU_ae : ∀ᵐ x ∂(γ t).toFiniteMeasure.toMeasure, x ∈ U := hpoint.mono fun _ hx ↦ hSU hx.1
    have hrest : (γ t).toFiniteMeasure.toMeasure.restrict U = (γ t).toFiniteMeasure.toMeasure := by
      apply Measure.ext
      intro A hA
      rw [Measure.restrict_apply hA]
      have hcompl : (γ t).toFiniteMeasure.toMeasure Uᶜ = 0 := ae_iff.mp hU_ae
      have hdiff : (γ t).toFiniteMeasure.toMeasure (A \ U) = 0 :=
        measure_mono_null (fun x hx ↦ hx.2) hcompl
      have hsub : A ∩ U ⊆ A := inter_subset_left
      have hdisj : Disjoint (A ∩ U) (A \ U) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
      have hunion : (A ∩ U) ∪ (A \ U) = A := Set.inter_union_sdiff A U
      calc
        (γ t).toFiniteMeasure.toMeasure (A ∩ U)
            = (γ t).toFiniteMeasure.toMeasure (A ∩ U) + (γ t).toFiniteMeasure.toMeasure (A \ U) := by
              rw [hdiff, add_zero]
        _ = (γ t).toFiniteMeasure.toMeasure ((A ∩ U) ∪ (A \ U)) :=
              (measure_union hdisj (hA.diff hU.measurableSet)).symm
        _ = (γ t).toFiniteMeasure.toMeasure A := by rw [hunion]
    rw [← hrest]
    exact hV.continuousOn.aestronglyMeasurable hU.measurableSet
  have hV_int : Integrable V (γ t).toFiniteMeasure.toMeasure := by
    have hdom_int :
        Integrable (fun x ↦ |lam / 2| + |(1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x|)
          (γ t).toFiniteMeasure.toMeasure :=
      (integrable_const _).add hRHS_int.abs
    refine hdom_int.mono' hV_aemeas ?_
    filter_upwards [hpoint] with x hx
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 : -|lam / 2| ≤ lam / 2 := neg_abs_le _
      have h2 : 0 ≤ |(1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x| := abs_nonneg _
      linarith [hx.2.1]
    · have h1 : (1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x ≤
          |(1 - t) * P0 x + t * P1 x - lam / 2 * t * (1 - t) * Spd x| := le_abs_self _
      have h2 : 0 ≤ |lam / 2| := abs_nonneg _
      linarith [hx.2.2]
  refine ⟨hV_int, ?_⟩
  have hint := integral_mono_ae hV_int hRHS_int (hpoint.mono fun _ hx ↦ hx.2.2)
  rw [integral_sub hP01_int (hSpd_int.const_mul _),
    integral_add (hP0_int.const_mul (1 - t)) (hP1_int.const_mul t),
    integral_const_mul, integral_const_mul, integral_const_mul, hP0_eq, hP1_eq, hSpd_eq] at hint
  exact hint

/-- `[on actual measures]` **Lemma 3.1(2) global strong geodesic `λ_V`-convexity of `𝒱(μ) = ∫ V dμ` on `(HKMeasure E, HK)`.**
If `V : E → ℝ` is `C²` on all of `E` and satisfies `ConeHessianLowerBound Set.univ V lam`, then
`potentialEnergy V` is `StronglyGeodesicallyConvex` with constant `lam` on `HKMeasure E`. -/
theorem potentialEnergy_stronglyGeodesicallyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {V : E → ℝ} {lam : ℝ} (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam) :
    StronglyGeodesicallyConvex (potentialEnergy V) lam := by
  rw [prelim_rem_convexity_i_endpoint_iff]
  intro γ hγ h0 h1 t ht
  rw [mem_dom_potentialEnergy_iff] at h0 h1
  obtain ⟨hIt, hineq⟩ := potentialEnergy_endpointInequality_of_coneHessian
    convex_univ isOpen_univ subset_rfl hV.contDiffOn hH hγ
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _) h0 h1 ht
  have hval (s : ℝ) (hs : Integrable V (γ s).toFiniteMeasure.toMeasure) :
      potentialEnergy V (γ s) = ((∫ x, V x ∂(γ s).toFiniteMeasure.toMeasure : ℝ) : EReal) := by
    unfold potentialEnergy
    simp only [hs, ↓reduceIte]
  rw [hval t hIt, hval 0 h0, hval 1 h1, EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
  exact hineq

/-- `[on actual measures]` **Additively confined negative-power energy `𝓔_{q, V}` on `HKMeasure E` (equation `(3.1)`).**
Takes the real value `∫ V dμ - ∫ ρ^q dm` whenever both `V ∈ L¹(μ)` and `ρ^q ∈ L¹(m)`, and `+∞`
otherwise. Under the Young coercivity hypotheses of Lemma 3.1(1), `V ∈ L¹(μ)` automatically implies
`ρ^q ∈ L¹(m)`, so `dom (confinedNegPowerEnergy m q V) = {μ | Integrable V μ}`. -/
def confinedNegPowerEnergy {X : Type*} [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
    (q : ℝ) (V : X → ℝ) (μ : HKMeasure X) : EReal := by
  classical
  exact if Integrable V (μ.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ m x ^ q) m
    then ((∫ x, V x ∂(μ.toFiniteMeasure : Measure X) -
            ∫ x, measureDensity μ m x ^ q ∂m : ℝ) : EReal)
    else ⊤

/-- `[on actual measures]` `confinedNegPowerEnergy m q V` never takes the value `-∞` (`NeverBot`). -/
theorem confinedNegPowerEnergy_ne_bot {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (q : ℝ) (V : X → ℝ) :
    NeverBot (confinedNegPowerEnergy m q V) := by
  intro μ
  unfold confinedNegPowerEnergy
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

/-- `[on actual measures]` The confined negative-power energy vanishes at the zero measure `⟨0⟩`
for every `q > 0`, σ-finite reference `m`, and potential `V`. -/
theorem confinedNegPowerEnergy_zero {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] {q : ℝ} (hq0 : 0 < q) (V : X → ℝ) :
    confinedNegPowerEnergy m q V (⟨0⟩ : HKMeasure X) = 0 := by
  have hV0 : Integrable V ((⟨0⟩ : HKMeasure X).toFiniteMeasure : Measure X) :=
    integrable_zero_measure
  have hdens0 : measureDensity (⟨0⟩ : HKMeasure X) m =ᵐ[m] 0 := by
    filter_upwards [Measure.rnDeriv_zero m] with x hx
    change (((0 : Measure X).rnDeriv m) x).toReal = 0
    rw [hx]
    rfl
  have hρq0 : (fun x : X ↦ measureDensity (⟨0⟩ : HKMeasure X) m x ^ q) =ᵐ[m] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hdens0] with x hx
    rw [hx, Pi.zero_apply, Real.zero_rpow hq0.ne']
  have hρ_int : Integrable (fun x ↦ measureDensity (⟨0⟩ : HKMeasure X) m x ^ q) m :=
    (integrable_zero X ℝ m).congr hρq0.symm
  unfold confinedNegPowerEnergy
  rw [ite_eq_left ⟨hV0, hρ_int⟩]
  change (((∫ x, V x ∂(0 : Measure X)) - ∫ x, measureDensity (⟨0⟩ : HKMeasure X) m x ^ q ∂m : ℝ) : EReal) = 0
  rw [integral_congr_ae hρq0, integral_zero_measure, integral_zero, sub_self]
  rfl

/-- The confined energy is the difference of the two integrals when both are finite. -/
theorem confinedNegPowerEnergy_of_dom {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (q : ℝ) (V : X → ℝ) (μ : HKMeasure X)
    (h : Integrable V (μ.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ m x ^ q) m) :
    confinedNegPowerEnergy m q V μ =
      ((∫ x, V x ∂(μ.toFiniteMeasure : Measure X) -
        ∫ x, measureDensity μ m x ^ q ∂m : ℝ) : EReal) := by
  unfold confinedNegPowerEnergy
  simp [h]

private theorem confinedNegPowerEnergy_of_not_dom {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (q : ℝ) (V : X → ℝ) (μ : HKMeasure X)
    (h : ¬ (Integrable V (μ.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ m x ^ q) m)) :
    confinedNegPowerEnergy m q V μ = ⊤ := by
  unfold confinedNegPowerEnergy
  simp [h]

/-- A finite value of the confined energy requires both defining integrals to exist. -/
theorem integrable_of_mem_dom_confinedNegPowerEnergy {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] {q : ℝ} {V : X → ℝ} {μ : HKMeasure X}
    (hμ : μ ∈ dom (confinedNegPowerEnergy m q V)) :
    Integrable V (μ.toFiniteMeasure : Measure X) ∧ Integrable (fun x ↦ measureDensity μ m x ^ q) m := by
  by_contra h
  exact (mem_dom.mp hμ).ne (confinedNegPowerEnergy_of_not_dom m q V μ h)

/-- Integrability and the integral of a potential split across the density and
singular components of a finite measure. -/
theorem integrable_measureDensity_split {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] (μ : HKMeasure X) {W : X → ℝ}
    (hW_int : Integrable W (μ.toFiniteMeasure : Measure X)) :
    Integrable (fun x ↦ W x * measureDensity μ m x) m ∧
      Integrable W ((μ.toFiniteMeasure : Measure X).singularPart m) ∧
      ∫ x, W x ∂(μ.toFiniteMeasure : Measure X) =
        ∫ x, W x * measureDensity μ m x ∂m +
          ∫ x, W x ∂((μ.toFiniteMeasure : Measure X).singularPart m) := by
  let ν : Measure X := (μ.toFiniteMeasure : Measure X)
  let ν_ac : Measure X := m.withDensity (ν.rnDeriv m)
  let ν_s : Measure X := ν.singularPart m
  have hdecomp : ν_s + ν_ac = ν := Measure.singularPart_add_rnDeriv ν m
  have hν_ac_le : ν_ac ≤ ν := by
    rw [← hdecomp]
    exact Measure.le_add_left le_rfl
  have hν_s_le : ν_s ≤ ν := by
    rw [← hdecomp]
    exact Measure.le_add_right le_rfl
  have hW_ac : Integrable W ν_ac := hW_int.mono_measure hν_ac_le
  have hW_s : Integrable W ν_s := hW_int.mono_measure hν_s_le
  have hrn_lt : ∀ᵐ x ∂m, ν.rnDeriv m x < ⊤ := Measure.rnDeriv_lt_top ν m
  have hW_mul_int : Integrable (fun x ↦ W x * measureDensity μ m x) m := by
    have h := (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv ν m).aemeasurable hrn_lt).mp hW_ac
    refine h.congr (Eventually.of_forall fun x ↦ ?_)
    change (ν.rnDeriv m x).toReal • W x = W x * measureDensity μ m x
    rw [smul_eq_mul, mul_comm]
    rfl
  have hW_ac_eq : ∫ x, W x ∂ν_ac = ∫ x, W x * measureDensity μ m x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (Measure.measurable_rnDeriv ν m).aemeasurable
      hrn_lt]
    congr 1
    funext x
    rw [smul_eq_mul, mul_comm]
    rfl
  have hsum : ∫ x, W x ∂ν = ∫ x, W x ∂ν_s + ∫ x, W x ∂ν_ac := by
    conv_lhs => rw [← hdecomp]
    exact integral_add_measure hW_s hW_ac
  refine ⟨hW_mul_int, hW_s, ?_⟩
  rw [hsum, hW_ac_eq, add_comm]

/-- `[on actual measures]` **Lemma 3.1(1) (Measure-level Young coercivity `(3.2)` on `HKMeasure X`).**
For any σ-finite reference `m`, `0 < q < 1`, potential `V : X → ℝ`, and offset `C0 : ℝ` with
`W := V + C0 > 0` everywhere and `W^{-(q/(1-q))} ∈ L¹(m)`: every `μ : HKMeasure X` with
`Integrable V μ` automatically satisfies `Integrable (ρ^q) m`, `energyNegative (negPow q) m μ ≠ ⊤`,
`μ ∈ dom (confinedNegPowerEnergy m q V)`, and the exact coercivity bound `(3.2)`:
`(1/2) ∫ W dμ ≤ 𝓔_{q, V}(μ) + C0 * μ(X) + (1 - q) (2 q)^{q/(1-q)} ∫ W^{-q/(1-q)} dm`. -/
theorem confinedNegPowerEnergy_young_coercivity {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m)
    {μ : HKMeasure X} (hV_int : Integrable V (μ.toFiniteMeasure : Measure X)) :
    Integrable (fun x ↦ measureDensity μ m x ^ q) m ∧
      energyNegative (negPow q) m μ ≠ ⊤ ∧
      μ ∈ dom (confinedNegPowerEnergy m q V) ∧
      (1 / 2) * ∫ x, (V x + C0) ∂(μ.toFiniteMeasure : Measure X) ≤
        (confinedNegPowerEnergy m q V μ).toReal +
          C0 * (μ.toFiniteMeasure : Measure X).real Set.univ +
          (1 - q) * (2 * q) ^ (q / (1 - q)) *
            ∫ x, (V x + C0) ^ (-(q / (1 - q))) ∂m := by
  let W : X → ℝ := fun x ↦ V x + C0
  have hW_nn : ∀ x, 0 ≤ W x := fun x ↦ (hW_pos x).le
  have hW_int_μ : Integrable W (μ.toFiniteMeasure : Measure X) :=
    hV_int.add (integrable_const C0)
  obtain ⟨hW_mul_int, _, hW_split⟩ := integrable_measureDensity_split m μ hW_int_μ
  have hρ_meas : AEStronglyMeasurable (fun x ↦ measureDensity μ m x ^ q) m :=
    ((measureDensity_measurable μ m).pow_const q).aestronglyMeasurable
  have hρ_dom :
      Integrable (fun x ↦ (1 / 2) * (W x * measureDensity μ m x) +
        (1 - q) * (2 * q) ^ (q / (1 - q)) * W x ^ (-(q / (1 - q)))) m :=
    (hW_mul_int.const_mul (1 / 2)).add (hW_int.const_mul _)
  have hρ_int : Integrable (fun x ↦ measureDensity μ m x ^ q) m := by
    refine hρ_dom.mono' hρ_meas (Eventually.of_forall fun x ↦ ?_)
    have hρ_nn : 0 ≤ measureDensity μ m x := measureDensity_nonneg μ m x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hρ_nn q)]
    have hy := young_negPower_coercivity_split hq0 hq1 (hW_pos x) hρ_nn
    dsimp only [W]
    linarith
  have hneg_ne : energyNegative (negPow q) m μ ≠ ⊤ := by
    unfold energyNegative negPow
    simp only [neg_neg]
    exact ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x ↦
      Real.rpow_nonneg (measureDensity_nonneg μ m x) q)).mp hρ_int.hasFiniteIntegral).ne
  have hdom : μ ∈ dom (confinedNegPowerEnergy m q V) := by
    change confinedNegPowerEnergy m q V μ < ⊤
    rw [confinedNegPowerEnergy_of_dom m q V μ ⟨hV_int, hρ_int⟩]
    exact EReal.coe_lt_top _
  have hval : (confinedNegPowerEnergy m q V μ).toReal =
      ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, measureDensity μ m x ^ q ∂m := by
    rw [confinedNegPowerEnergy_of_dom m q V μ ⟨hV_int, hρ_int⟩, EReal.toReal_coe]
  have hint_ac :
      ∫ x, measureDensity μ m x ^ q ∂m ≤
        (1 / 2) * ∫ x, W x * measureDensity μ m x ∂m +
          (1 - q) * (2 * q) ^ (q / (1 - q)) * ∫ x, W x ^ (-(q / (1 - q))) ∂m := by
    have h1 := integral_mono hρ_int hρ_dom fun x ↦ by
      have hy := young_negPower_coercivity_split hq0 hq1 (hW_pos x) (measureDensity_nonneg μ m x)
      dsimp only [W]
      linarith
    rw [integral_add (hW_mul_int.const_mul (1 / 2)) (hW_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hsing_nn : 0 ≤ ∫ x, W x ∂((μ.toFiniteMeasure : Measure X).singularPart m) :=
    integral_nonneg hW_nn
  have hW_eq_V :
      ∫ x, W x ∂(μ.toFiniteMeasure : Measure X) =
        ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) +
          C0 * (μ.toFiniteMeasure : Measure X).real Set.univ := by
    dsimp only [W]
    rw [integral_add hV_int (integrable_const C0), integral_const, smul_eq_mul, mul_comm]
  refine ⟨hρ_int, hneg_ne, hdom, ?_⟩
  rw [hval]
  linarith

/-- The effective domain in E6 Lemma 3.1(1) consists of the measures integrating
the potential whenever the reciprocal shifted weight is integrable. -/
theorem mem_dom_confinedNegPowerEnergy_iff {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] {q C0 : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) (μ : HKMeasure X) :
    μ ∈ dom (confinedNegPowerEnergy m q V) ↔ Integrable V (μ.toFiniteMeasure : Measure X) := by
  constructor
  · exact fun h ↦ (integrable_of_mem_dom_confinedNegPowerEnergy m h).1
  · intro hV
    exact (confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int hV).2.2.1

/-- `[on actual measures]` **Lemma 3.1(1) (Unique global equilibrium `μ_∞ = (q/V)^{1/(1-q)} m` on `HKMeasure X`).**
For any σ-finite reference `m`, `0 < q < 1`, measurable `V : X → ℝ` with uniform positive floor
`0 < v_min ≤ V x` everywhere, and `V^{-(q/(1-q))} ∈ L¹(m)`: the absolutely continuous finite
measure `μ_∞` with density `ρ_∞(x) := (q / V x)^{1/(1-q)}` lies in `dom (confinedNegPowerEnergy m q V)`,
achieves exact energy `-((1 - q) * q^{q/(1-q)} * ∫ V^{-q/(1-q)} dm)`, minimizes
`confinedNegPowerEnergy m q V` over ALL of `HKMeasure X`, and is the UNIQUE global minimiser. -/
theorem confinedNegPowerEnergy_unique_global_minimiser {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SigmaFinite m] {q v_min : ℝ} {V : X → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hv : 0 < v_min) (hV_meas : Measurable V)
    (hV_ge : ∀ x, v_min ≤ V x)
    (hW_int : Integrable (fun x ↦ V x ^ (-(q / (1 - q)))) m) :
    let ρ_inf : X → ℝ := fun x ↦ (q / V x) ^ (1 / (1 - q))
    ∃ μ_inf : HKMeasure X,
      (μ_inf.toFiniteMeasure : Measure X) = m.withDensity (fun x ↦ ENNReal.ofReal (ρ_inf x)) ∧
      confinedNegPowerEnergy m q V μ_inf =
        ((-((1 - q) * q ^ (q / (1 - q)) * ∫ x, V x ^ (-(q / (1 - q))) ∂m) : ℝ) : EReal) ∧
      (∀ μ : HKMeasure X, confinedNegPowerEnergy m q V μ_inf ≤ confinedNegPowerEnergy m q V μ) ∧
      (∀ μ : HKMeasure X, confinedNegPowerEnergy m q V μ = confinedNegPowerEnergy m q V μ_inf →
        μ = μ_inf) := by
  intro ρ_inf
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hV_pos : ∀ x, 0 < V x := fun x ↦ hv.trans_le (hV_ge x)
  have hρ_nn : ∀ x, 0 ≤ ρ_inf x := fun x ↦
    Real.rpow_nonneg (div_nonneg hq0.le (hV_pos x).le) _
  have hρ_meas : Measurable ρ_inf :=
    (measurable_const.div hV_meas).pow_const (1 / (1 - q))
  have hρ_int : Integrable ρ_inf m :=
    integrable_equilibDensity_of_weight_integrable hq0 hq1 hv hV_ge
      hV_meas.aestronglyMeasurable hW_int
  have hfin : IsFiniteMeasure (m.withDensity (fun x ↦ ENNReal.ofReal (ρ_inf x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hρ_nn)).mp hρ_int.hasFiniteIntegral
  let μ_inf : HKMeasure X := ⟨⟨m.withDensity (fun x ↦ ENNReal.ofReal (ρ_inf x)), hfin⟩⟩
  have hμ_eq : (μ_inf.toFiniteMeasure : Measure X) =
      m.withDensity (fun x ↦ ENNReal.ofReal (ρ_inf x)) := rfl
  have hrn_inf : measureDensity μ_inf m =ᵐ[m] ρ_inf := by
    have h := Measure.rnDeriv_withDensity m (hρ_meas.ennreal_ofReal)
    filter_upwards [h] with x hx
    change ((μ_inf.toFiniteMeasure : Measure X).rnDeriv m x).toReal = ρ_inf x
    rw [hμ_eq, hx, ENNReal.toReal_ofReal (hρ_nn x)]
  have hVρ_eq : ∀ x, V x * ρ_inf x = q ^ (1 / (1 - q)) * V x ^ (-(q / (1 - q))) := by
    intro x
    dsimp only [ρ_inf]
    rw [Real.div_rpow hq0.le (hV_pos x).le]
    have hVx : V x / V x ^ (1 / (1 - q)) = V x ^ (-(q / (1 - q))) := by
      calc
        V x / V x ^ (1 / (1 - q)) = V x ^ (1 : ℝ) / V x ^ (1 / (1 - q)) := by rw [Real.rpow_one]
        _ = V x ^ (1 - 1 / (1 - q)) := (Real.rpow_sub (hV_pos x) 1 (1 / (1 - q))).symm
        _ = V x ^ (-(q / (1 - q))) := by
          congr 1
          field_simp [h1q.ne']
          ring
    calc
      V x * (q ^ (1 / (1 - q)) / V x ^ (1 / (1 - q)))
          = q ^ (1 / (1 - q)) * (V x / V x ^ (1 / (1 - q))) := by ring
      _ = q ^ (1 / (1 - q)) * V x ^ (-(q / (1 - q))) := by rw [hVx]
  have hV_inf_int : Integrable V (μ_inf.toFiniteMeasure : Measure X) := by
    rw [hμ_eq]
    rw [integrable_withDensity_iff_integrable_smul₀' hρ_meas.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (hW_int.const_mul (q ^ (1 / (1 - q)))).congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm (ρ_inf x), hVρ_eq x]
  have hρq_eq : ∀ x, ρ_inf x ^ q = q ^ (q / (1 - q)) * V x ^ (-(q / (1 - q))) := by
    intro x
    dsimp only [ρ_inf]
    rw [← Real.rpow_mul (div_nonneg hq0.le (hV_pos x).le),
      show 1 / (1 - q) * q = q / (1 - q) by ring,
      Real.div_rpow hq0.le (hV_pos x).le, Real.rpow_neg (hV_pos x).le, div_eq_mul_inv]
  have hρq_inf_int : Integrable (fun x ↦ measureDensity μ_inf m x ^ q) m := by
    refine (hW_int.const_mul (q ^ (q / (1 - q)))).congr ?_
    filter_upwards [hrn_inf] with x hx
    rw [hx, hρq_eq x]
  have hinf_val :
      confinedNegPowerEnergy m q V μ_inf =
        ((-((1 - q) * q ^ (q / (1 - q)) * ∫ x, V x ^ (-(q / (1 - q))) ∂m) : ℝ) : EReal) := by
    rw [confinedNegPowerEnergy_of_dom m q V μ_inf ⟨hV_inf_int, hρq_inf_int⟩]
    congr 1
    have hI1 : ∫ x, V x ∂(μ_inf.toFiniteMeasure : Measure X) = ∫ x, V x * ρ_inf x ∂m := by
      rw [hμ_eq, integral_withDensity_eq_integral_toReal_smul₀ hρ_meas.ennreal_ofReal.aemeasurable
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1
      funext x
      rw [ENNReal.toReal_ofReal (hρ_nn x), smul_eq_mul, mul_comm]
    have hI2 : ∫ x, measureDensity μ_inf m x ^ q ∂m = ∫ x, ρ_inf x ^ q ∂m :=
      integral_congr_ae (hrn_inf.mono fun x hx ↦ by dsimp only; rw [hx])
    have hVρ_int : Integrable (fun x ↦ V x * ρ_inf x) m :=
      (hW_int.const_mul (q ^ (1 / (1 - q)))).congr (Eventually.of_forall fun x ↦ (hVρ_eq x).symm)
    have hρq_int' : Integrable (fun x ↦ ρ_inf x ^ q) m :=
      (hW_int.const_mul (q ^ (q / (1 - q)))).congr (Eventually.of_forall fun x ↦ (hρq_eq x).symm)
    rw [hI1, hI2, ← integral_sub hVρ_int hρq_int']
    have hfun : (fun x ↦ V x * ρ_inf x - ρ_inf x ^ q) =
        fun x ↦ -((1 - q) * q ^ (q / (1 - q))) * V x ^ (-(q / (1 - q))) := by
      funext x
      have heq := young_negPower_eq_at_equilib hq0 hq1 (hV_pos x)
      dsimp only [ρ_inf] at heq ⊢
      linarith
    rw [hfun, integral_const_mul]
    ring
  have hmin : ∀ μ : HKMeasure X,
      confinedNegPowerEnergy m q V μ_inf ≤ confinedNegPowerEnergy m q V μ := by
    intro μ
    by_cases hdom : Integrable V (μ.toFiniteMeasure : Measure X) ∧
        Integrable (fun x ↦ measureDensity μ m x ^ q) m
    · rw [hinf_val, confinedNegPowerEnergy_of_dom m q V μ hdom, EReal.coe_le_coe_iff]
      obtain ⟨hV_mul, _, hV_split⟩ := integrable_measureDensity_split m μ hdom.1
      have hterm1 : Integrable (fun x ↦ V x * measureDensity μ m x - measureDensity μ m x ^ q) m :=
        hV_mul.sub hdom.2
      have hdiff_nn :
          0 ≤ ∫ x, ((V x * measureDensity μ m x - measureDensity μ m x ^ q) +
            (1 - q) * q ^ (q / (1 - q)) * V x ^ (-(q / (1 - q)))) ∂m := by
        apply integral_nonneg
        intro x
        show 0 ≤ (V x * measureDensity μ m x - measureDensity μ m x ^ q) +
          (1 - q) * q ^ (q / (1 - q)) * V x ^ (-(q / (1 - q)))
        have hy := young_negPower_lower_bound hq0 hq1 (hV_pos x) (measureDensity_nonneg μ m x)
        linarith
      rw [integral_add hterm1 (hW_int.const_mul _), integral_sub hV_mul hdom.2,
        integral_const_mul] at hdiff_nn
      have hsing_nn : 0 ≤ ∫ x, V x ∂((μ.toFiniteMeasure : Measure X).singularPart m) :=
        integral_nonneg fun x ↦ (hV_pos x).le
      linarith
    · rw [confinedNegPowerEnergy_of_not_dom m q V μ hdom]
      exact le_top
  refine ⟨μ_inf, hμ_eq, hinf_val, hmin, ?_⟩
  intro μ heq
  have hdom : Integrable V (μ.toFiniteMeasure : Measure X) ∧
      Integrable (fun x ↦ measureDensity μ m x ^ q) m := by
    by_contra hnot
    rw [confinedNegPowerEnergy_of_not_dom m q V μ hnot, hinf_val] at heq
    exact EReal.coe_ne_top _ heq.symm
  have hval_eq :
      ∫ x, V x ∂(μ.toFiniteMeasure : Measure X) - ∫ x, measureDensity μ m x ^ q ∂m =
        -((1 - q) * q ^ (q / (1 - q)) * ∫ x, V x ^ (-(q / (1 - q))) ∂m) := by
    rw [hinf_val, confinedNegPowerEnergy_of_dom m q V μ hdom] at heq
    exact EReal.coe_injective heq
  obtain ⟨hV_mul, hV_s, hV_split⟩ := integrable_measureDensity_split m μ hdom.1
  let D : X → ℝ := fun x ↦
    (V x * measureDensity μ m x - measureDensity μ m x ^ q) +
      (1 - q) * q ^ (q / (1 - q)) * V x ^ (-(q / (1 - q)))
  have hterm1 : Integrable (fun x ↦ V x * measureDensity μ m x - measureDensity μ m x ^ q) m :=
    hV_mul.sub hdom.2
  have hD_int : Integrable D m := hterm1.add (hW_int.const_mul _)
  have hD_nn : ∀ x, 0 ≤ D x := fun x ↦ by
    have hy := young_negPower_lower_bound hq0 hq1 (hV_pos x) (measureDensity_nonneg μ m x)
    dsimp only [D]
    linarith
  have hD_int_eq :
      ∫ x, D x ∂m + ∫ x, V x ∂((μ.toFiniteMeasure : Measure X).singularPart m) = 0 := by
    have h1 : ∫ x, D x ∂m =
        (∫ x, V x * measureDensity μ m x ∂m - ∫ x, measureDensity μ m x ^ q ∂m) +
          (1 - q) * q ^ (q / (1 - q)) * ∫ x, V x ^ (-(q / (1 - q))) ∂m := by
      dsimp only [D]
      rw [integral_add hterm1 (hW_int.const_mul _), integral_sub hV_mul hdom.2,
        integral_const_mul]
    linarith
  have hD_zero : ∫ x, D x ∂m = 0 := by
    have h1 : 0 ≤ ∫ x, D x ∂m := integral_nonneg hD_nn
    have h2 : 0 ≤ ∫ x, V x ∂((μ.toFiniteMeasure : Measure X).singularPart m) :=
      integral_nonneg fun x ↦ (hV_pos x).le
    linarith
  have hs_zero : ∫ x, V x ∂((μ.toFiniteMeasure : Measure X).singularPart m) = 0 := by linarith
  have hsing_eq0 : (μ.toFiniteMeasure : Measure X).singularPart m = 0 := by
    let ν_s := (μ.toFiniteMeasure : Measure X).singularPart m
    have hfin_s : IsFiniteMeasure ν_s :=
      isFiniteMeasure_of_le (μ.toFiniteMeasure : Measure X) (Measure.singularPart_le _ _)
    have hle : v_min * ν_s.real Set.univ ≤ ∫ x, V x ∂ν_s := by
      have h1 := integral_mono (integrable_const v_min) hV_s hV_ge
      rwa [integral_const, smul_eq_mul, mul_comm] at h1
    have hreal0 : ν_s.real Set.univ = 0 := by
      have hnn : 0 ≤ ν_s.real Set.univ := ENNReal.toReal_nonneg
      nlinarith
    have huniv0 : ν_s Set.univ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top ν_s Set.univ)
    exact Measure.measure_univ_eq_zero.mp huniv0
  have hD_ae0 : D =ᵐ[m] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hD_nn) hD_int).mp hD_zero
  have hrn_eq : measureDensity μ m =ᵐ[m] ρ_inf := by
    filter_upwards [hD_ae0] with x hx
    by_contra hne
    have hlt := young_negPower_strict_of_ne hq0 hq1 (hV_pos x) (measureDensity_nonneg μ m x) hne
    have hx' : D x = 0 := hx
    dsimp only [D] at hx'
    linarith
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  change (μ.toFiniteMeasure : Measure X) = (μ_inf.toFiniteMeasure : Measure X)
  rw [← Measure.singularPart_add_rnDeriv (μ.toFiniteMeasure : Measure X) m, hsing_eq0, zero_add,
    hμ_eq]
  apply withDensity_congr_ae
  filter_upwards [Measure.rnDeriv_lt_top (μ.toFiniteMeasure : Measure X) m, hrn_eq] with x hlt hEq
  rw [← ENNReal.ofReal_toReal hlt.ne]
  exact congrArg ENNReal.ofReal hEq

/-- For an integrable negative-power moment, the relaxed energy equals the
negative density integral, including on measures with a singular part. -/
theorem relaxedEnergy_negPow_of_integrable {X : Type*} [MeasurableSpace X] (m : Measure X)
    [SigmaFinite m] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (μ : HKMeasure X)
    (hρ : Integrable (fun x ↦ measureDensity μ m x ^ q) m)
    (hn : energyNegative (negPow q) m μ ≠ ⊤) :
    relaxedEnergy (negPow q) (isEnergyDensity_neg_rpow hq0 hq1.le) m μ hn =
      ((-(∫ x, measureDensity μ m x ^ q ∂m) : ℝ) : EReal) := by
  have hp : energyPositive (negPow q) m μ = 0 := by
    simp [energyPositive, negPow, ENNReal.ofReal_eq_zero.mpr
      (neg_nonpos.mpr (Real.rpow_nonneg (measureDensity_nonneg μ m _) q))]
  have hs : slopeInf (negPow q) = 0 := slopeInf_neg_rpow hq0 hq1
  unfold relaxedEnergy
  rw [hp, hs, zero_mul, add_zero, EReal.coe_ennreal_zero, zero_sub,
    ← EReal.coe_ennreal_toReal hn, EReal.coe_neg,
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (measureDensity_nonneg μ m x) q)
      hρ.aestronglyMeasurable]
  simp [energyNegative, negPow]

/-- `[on actual measures]` **Lemma 3.1(3) (Global strong geodesic `λ_V`-convexity of `𝓔_{q, V}` on `(HKMeasure E, HK)` for all admissible `(d, q)`).**
Let `E` be a finite-dimensional real inner product space with Haar measure `m`, `(finrank ℝ E, q)`
in `EVIPaper.Sec4.QRange` (covering ALL admissible pairs including both critical endpoints
`(d = 1, q = 1/3)` and `(d = 2, q = 1/2)`), `V : E → ℝ` `C²` on `E` with
`ConeHessianLowerBound Set.univ V lam`, and offset `C0 : ℝ` such that `V + C0 > 0` everywhere and
`(V + C0)^{-(q/(1-q))} ∈ L¹(m)`. Then `confinedNegPowerEnergy m q V` is `StronglyGeodesicallyConvex`
with constant `lam` on `(HKMeasure E, HK)`. -/
theorem confinedNegPowerEnergy_stronglyGeodesicallyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]
    {q lam C0 : ℝ} {V : E → ℝ}
    (hr : QRange (Module.finrank ℝ E) q)
    (hV : ContDiff ℝ 2 V) (hH : ConeHessianLowerBound Set.univ V lam)
    (hW_pos : ∀ x, 0 < V x + C0)
    (hW_int : Integrable (fun x ↦ (V x + C0) ^ (-(q / (1 - q)))) m) :
    StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) lam := by
  obtain ⟨hd, hq0, hq1, hLMS⟩ := qRange_admissible_params hr
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  rw [prelim_rem_convexity_i_endpoint_iff]
  intro γ hγ h0 h1 t ht
  obtain ⟨hV0, hρ0⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m h0
  obtain ⟨hV1, hρ1⟩ := integrable_of_mem_dom_confinedNegPowerEnergy m h1
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [confinedNegPowerEnergy_of_dom m q V (γ 0) ⟨hV0, hρ0⟩,
      confinedNegPowerEnergy_of_dom m q V (γ 1) ⟨hV1, hρ1⟩,
      EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  rcases ht.2.eq_or_lt with rfl | ht1
  · rw [confinedNegPowerEnergy_of_dom m q V (γ 0) ⟨hV0, hρ0⟩,
      confinedNegPowerEnergy_of_dom m q V (γ 1) ⟨hV1, hρ1⟩,
      EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
    ring_nf
    exact le_rfl
  obtain ⟨hVt, hV_ineq⟩ := potentialEnergy_endpointInequality_of_coneHessian
    convex_univ isOpen_univ subset_rfl hV.contDiffOn hH hγ
    (Eventually.of_forall fun _ ↦ mem_univ _) (Eventually.of_forall fun _ ↦ mem_univ _) hV0 hV1 ht
  obtain ⟨_, hn0, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int hV0
  obtain ⟨_, hn1, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int hV1
  obtain ⟨hρt, hnt, _, _⟩ :=
    confinedNegPowerEnergy_young_coercivity m hq0 hq1 hW_pos hW_int hVt
  have h0_lt : relaxedEnergy (negPow q) hE m (γ 0) hn0 < ⊤ := by
    rw [relaxedEnergy_negPow_of_integrable m hq0 hq1 (γ 0) hρ0 hn0]; exact EReal.coe_lt_top _
  have h1_lt : relaxedEnergy (negPow q) hE m (γ 1) hn1 < ⊤ := by
    rw [relaxedEnergy_negPow_of_integrable m hq0 hq1 (γ 1) hρ1 hn1]; exact EReal.coe_lt_top _
  have hchord := relaxedEnergy_geodesic_chord m hγ hE (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    hLMS ht0 ht1 hn0 hn1 hnt h0_lt h1_lt
  rw [relaxedEnergy_negPow_of_integrable m hq0 hq1 (γ t) hρt hnt, relaxedEnergy_negPow_of_integrable m hq0 hq1 (γ 0) hρ0 hn0, relaxedEnergy_negPow_of_integrable m hq0 hq1 (γ 1) hρ1 hn1,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff] at hchord
  rw [confinedNegPowerEnergy_of_dom m q V (γ t) ⟨hVt, hρt⟩,
    confinedNegPowerEnergy_of_dom m q V (γ 0) ⟨hV0, hρ0⟩,
    confinedNegPowerEnergy_of_dom m q V (γ 1) ⟨hV1, hρ1⟩,
    EReal.toReal_coe, EReal.toReal_coe, EReal.coe_le_coe_iff]
  linarith

/-- `[on actual measures]` **Concrete Lemma 3.1 theorem for `V(x) = α + β (1 + ‖x‖²)^{p/2}` on `(HKMeasure E, HK)`.**
Covers ALL admissible `(d, q)` in `QRange (finrank ℝ E) q` (including BOTH critical endpoints
`(d = 1, q = 1/3)` and `(d = 2, q = 1/2)`), every `α ∈ ℝ`, `β > 0`, and every real
`p > (finrank ℝ E) * (1 - q) / q`: `confinedNegPowerEnergy m q V` is strongly geodesically
`2 α`-convex on `(HKMeasure E, HK)`. -/
theorem confinedNegPowerEnergy_smoothPower_stronglyConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [m.IsAddHaarMeasure]
    {q α β p : ℝ}
    (hr : QRange (Module.finrank ℝ E) q) (hβ : 0 < β)
    (hp : (Module.finrank ℝ E : ℝ) * (1 - q) / q < p) :
    let V : E → ℝ := fun x ↦ α + β * (1 + ‖x‖ ^ 2) ^ (p / 2)
    StronglyGeodesicallyConvex (confinedNegPowerEnergy m q V) (2 * α) := by
  intro V
  obtain ⟨_, hq0, hq1, _⟩ := qRange_admissible_params hr
  have hp_pos : 0 < p := by
    have hnn : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) * (1 - q) / q := by
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      positivity
    exact hnn.trans_lt hp
  obtain ⟨hV_c2, hV_H⟩ := smoothPowerPotential_coneHessian (E := E) (α := α) hp_pos.le hβ.le
  obtain ⟨_, hW_pos, hW_int⟩ :=
    smoothPower_shift_integrable m hq0 hq1 hβ hp (α := α) (C0 := 1 - α) (by linarith)
  exact confinedNegPowerEnergy_stronglyGeodesicallyConvex m hr hV_c2 hV_H hW_pos hW_int

end EVIPaper.E6
