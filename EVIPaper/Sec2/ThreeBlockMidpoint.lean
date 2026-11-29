module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.FarCut
public import EVIPaper.Found.E.OptimalMidpointTriple
public import EVIPaper.Found.E.ReactionUniqueness
public import EVIPaper.Found.M.HomogeneousRestriction
public import EVIPaper.Sec2.SphericalGeodesics
import Mathlib.Tactic

/-!
# Midpoints of probabilities on three separated sets

For endpoints that share one block and have disjoint remaining blocks, the HK
and SHK distances and unique midpoints can be computed on the measures.

Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Metric Set Filter Real
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.PhysicalCone
open scoped ENNReal NNReal Topology

section ThreeBlock

variable {X : Type*} [MeasurableSpace X]

/-- `[on actual measures]` The two-block probability `cos² ε • μ₁ + sin² ε • μ₂` in `SHKMeasure X`. -/
def threeBlockEndpoint (μ₁ μ₂ : SHKMeasure X) (ε : ℝ) : SHKMeasure X :=
  let a : ℝ≥0 := (Real.cos ε ^ 2).toNNReal
  let b : ℝ≥0 := (Real.sin ε ^ 2).toNNReal
  ⟨⟨(a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X), by
    refine ⟨?_⟩
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      a, b, ← ENNReal.coe_add]
    have h1 : (Real.cos ε ^ 2).toNNReal + (Real.sin ε ^ 2).toNNReal = 1 := by
      ext
      simp only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ (sq_nonneg _)]
      exact Real.cos_sq_add_sin_sq ε
    rw [h1, ENNReal.coe_one]⟩⟩

/-- `[on actual measures]` The 3-block `HK` midpoint `cos² ε • μ₁ + (sin² ε / 4) • (μ₂ + μ₃)`. -/
def threeBlockMidHK (μ₁ μ₂ μ₃ : SHKMeasure X) (ε : ℝ) : HKMeasure X :=
  let a : ℝ≥0 := (Real.cos ε ^ 2).toNNReal
  let q : ℝ≥0 := (Real.sin ε ^ 2 / 4).toNNReal
  ⟨a • μ₁.toHKMeasure.toFiniteMeasure +
    q • μ₂.toHKMeasure.toFiniteMeasure +
    q • μ₃.toHKMeasure.toFiniteMeasure⟩

/-- `[on actual measures]` The normalized 3-block `SHK` midpoint
`M_ε⁻¹ • (cos² ε • μ₁ + (sin² ε / 4) • (μ₂ + μ₃))` with `M_ε = 1 - sin² ε / 2`. -/
def threeBlockMidSHK (μ₁ μ₂ μ₃ : SHKMeasure X) (ε : ℝ) : SHKMeasure X :=
  let M : ℝ := 1 - Real.sin ε ^ 2 / 2
  let a : ℝ≥0 := (Real.cos ε ^ 2 / M).toNNReal
  let q : ℝ≥0 := (Real.sin ε ^ 2 / (4 * M)).toNNReal
  ⟨⟨(a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (q : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X) +
      (q : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X), by
    refine ⟨?_⟩
    have hM_pos : 0 < M := by
      dsimp only [M]
      linarith [Real.sin_sq_le_one ε]
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one,
      a, q, ← ENNReal.coe_add]
    have h1 : (Real.cos ε ^ 2 / M).toNNReal + (Real.sin ε ^ 2 / (4 * M)).toNNReal +
        (Real.sin ε ^ 2 / (4 * M)).toNNReal = 1 := by
      ext
      have hnn1 : 0 ≤ Real.cos ε ^ 2 / M := div_nonneg (sq_nonneg _) hM_pos.le
      have hnn2 : 0 ≤ Real.sin ε ^ 2 / (4 * M) := div_nonneg (sq_nonneg _) (by positivity)
      simp only [NNReal.coe_add, NNReal.coe_one, Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2]
      have hcs := Real.cos_sq_add_sin_sq ε
      have hM_ne : M ≠ 0 := hM_pos.ne'
      have h4M_ne : 4 * M ≠ 0 := by positivity
      apply mul_left_cancel₀ h4M_ne
      have hL : 4 * M * (Real.cos ε ^ 2 / M + Real.sin ε ^ 2 / (4 * M) +
          Real.sin ε ^ 2 / (4 * M)) = 4 * Real.cos ε ^ 2 + 2 * Real.sin ε ^ 2 := by
        field_simp [hM_ne]
        ring
      rw [hL, mul_one]
      dsimp only [M]
      linarith
    rw [h1, ENNReal.coe_one]⟩⟩

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

omit [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
/-- Carriers separated beyond the HK transport cutoff are disjoint. -/
theorem disjoint_of_pi_div_two_lt_dist {A B : Set X}
    (hsep : ∀ x ∈ A, ∀ y ∈ B, Real.pi / 2 < dist x y) : Disjoint A B := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  have h := hsep x hxA x hxB
  rw [dist_self] at h
  linarith [Real.pi_pos]

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem measure_of_carrier_disjoint {μ : Measure X} {A B : Set X}
    (hdisj : Disjoint A B) (hμ : μ Aᶜ = 0) : μ B = 0 :=
  measure_mono_null (Set.disjoint_left.mp hdisj.symm) hμ

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem measure_restrict_of_carrier_subset {μ : Measure X} {A S : Set X}
    (hAS : A ⊆ S) (hμ : μ Aᶜ = 0) : μ.restrict S = μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [ae_iff]
  exact measure_mono_null (fun x hx hA ↦ hx (hAS hA)) hμ

omit [CompleteSpace X] in
/-- `[on actual measures]` **Exact squared `HK` distance `2 sin² ε` for the 3-block test pair.**
Requires three pairwise `(> π / 2)`-separated measurable carriers `B₁, B₂, B₃`. -/
theorem threeBlock_hkDistance_sq {B₁ B₂ B₃ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hB₃ : MeasurableSet B₃)
    (h12 : ∀ x ∈ B₁, ∀ y ∈ B₂, Real.pi / 2 < dist x y)
    (h13 : ∀ x ∈ B₁, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (h23 : ∀ x ∈ B₂, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (μ₁ μ₂ μ₃ : SHKMeasure X)
    (hμ₁ : (μ₁.toProbabilityMeasure : Measure X) B₁ᶜ = 0)
    (hμ₂ : (μ₂.toProbabilityMeasure : Measure X) B₂ᶜ = 0)
    (hμ₃ : (μ₃.toProbabilityMeasure : Measure X) B₃ᶜ = 0)
    (ε : ℝ) :
    hkDistance (threeBlockEndpoint μ₁ μ₂ ε).toHKMeasure
      (threeBlockEndpoint μ₁ μ₃ ε).toHKMeasure ^ 2 = 2 * Real.sin ε ^ 2 := by
  let ν₀ := threeBlockEndpoint μ₁ μ₂ ε
  let ν₁ := threeBlockEndpoint μ₁ μ₃ ε
  let a : ℝ≥0 := (Real.cos ε ^ 2).toNNReal
  let b : ℝ≥0 := (Real.sin ε ^ 2).toNNReal
  have hd12 : Disjoint B₁ B₂ := disjoint_of_pi_div_two_lt_dist h12
  have hd13 : Disjoint B₁ B₃ := disjoint_of_pi_div_two_lt_dist h13
  have hd23 : Disjoint B₂ B₃ := disjoint_of_pi_div_two_lt_dist h23
  have hν₀_12 : (ν₀.toHKMeasure.toFiniteMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 := by
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) (B₁ ∪ B₂)ᶜ = 0
    have h1 : (μ₁.toProbabilityMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inl hB)) hμ₁
    have h2 : (μ₂.toProbabilityMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inr hB)) hμ₂
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h1, h2, smul_zero, smul_zero,
      add_zero]
  have hsep_12_3 : ∀ x ∈ B₁ ∪ B₂, ∀ y ∈ B₃, Real.pi / 2 ≤ dist x y := by
    intro x hx y hy
    rcases hx with hx1 | hx2
    · exact (h13 x hx1 y hy).le
    · exact (h23 x hx2 y hy).le
  have hstep1 := hkDistance_farTarget_sq (hB₁.union hB₂) hB₃ hsep_12_3
    ν₀.toHKMeasure ν₁.toHKMeasure hν₀_12
  let η₁ : HKMeasure X := ⟨a • μ₁.toHKMeasure.toFiniteMeasure⟩
  have hν₁_rest : (⟨ν₁.toHKMeasure.toFiniteMeasure.restrict B₃ᶜ⟩ : HKMeasure X) = η₁ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)).restrict B₃ᶜ =
      (a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X)
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      measure_restrict_of_carrier_subset hd13.subset_compl_right hμ₁,
      Measure.restrict_eq_zero.mpr hμ₃, smul_zero, add_zero]
  have hν₁_B3 : ((ν₁.toHKMeasure.toFiniteMeasure : Measure X) B₃).toReal = Real.sin ε ^ 2 := by
    change (((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)) B₃).toReal = Real.sin ε ^ 2
    have h1 : (μ₁.toProbabilityMeasure : Measure X) B₃ = 0 :=
      measure_of_carrier_disjoint hd13 hμ₁
    have h3 : (μ₃.toProbabilityMeasure : Measure X) B₃ = 1 := by
      have htot := measure_add_measure_compl (μ := (μ₃.toProbabilityMeasure : Measure X)) hB₃
      rw [hμ₃, add_zero, measure_univ] at htot
      exact htot
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h3, mul_zero, zero_add,
      mul_one, ENNReal.coe_toReal, b, Real.coe_toNNReal _ (sq_nonneg _)]
  have hη₁_supp : (η₁.toFiniteMeasure : Measure X) B₁ᶜ = 0 := by
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X)) B₁ᶜ = 0
    simp [hμ₁]
  have hstep2 := hkDistance_farTarget_sq hB₁ hB₂ (fun x hx y hy ↦ (h12 x hx y hy).le)
    η₁ ν₀.toHKMeasure hη₁_supp
  have hν₀_rest : (⟨ν₀.toHKMeasure.toFiniteMeasure.restrict B₂ᶜ⟩ : HKMeasure X) = η₁ := by
    apply HKMeasure.equiv.injective
    apply FiniteMeasure.toMeasure_injective
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)).restrict B₂ᶜ =
      (a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X)
    rw [Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul,
      measure_restrict_of_carrier_subset hd12.subset_compl_right hμ₁,
      Measure.restrict_eq_zero.mpr hμ₂, smul_zero, add_zero]
  have hν₀_B2 : ((ν₀.toHKMeasure.toFiniteMeasure : Measure X) B₂).toReal = Real.sin ε ^ 2 := by
    change (((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) B₂).toReal = Real.sin ε ^ 2
    have h1 : (μ₁.toProbabilityMeasure : Measure X) B₂ = 0 :=
      measure_of_carrier_disjoint hd12 hμ₁
    have h2 : (μ₂.toProbabilityMeasure : Measure X) B₂ = 1 := by
      have htot := measure_add_measure_compl (μ := (μ₂.toProbabilityMeasure : Measure X)) hB₂
      rw [hμ₂, add_zero, measure_univ] at htot
      exact htot
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, h1, h2, mul_zero, zero_add,
      mul_one, ENNReal.coe_toReal, b, Real.coe_toNNReal _ (sq_nonneg _)]
  rw [hν₁_rest, hν₁_B3, hkDistance_comm ν₀.toHKMeasure η₁] at hstep1
  rw [hν₀_rest, hν₀_B2, hkDistance_self] at hstep2
  linarith

/-- `[on actual measures]` **Exact `SHK` distance `arccos(cos² ε)` for the 3-block test pair.** -/
theorem threeBlock_shkDistance {B₁ B₂ B₃ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hB₃ : MeasurableSet B₃)
    (h12 : ∀ x ∈ B₁, ∀ y ∈ B₂, Real.pi / 2 < dist x y)
    (h13 : ∀ x ∈ B₁, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (h23 : ∀ x ∈ B₂, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (μ₁ μ₂ μ₃ : SHKMeasure X)
    (hμ₁ : (μ₁.toProbabilityMeasure : Measure X) B₁ᶜ = 0)
    (hμ₂ : (μ₂.toProbabilityMeasure : Measure X) B₂ᶜ = 0)
    (hμ₃ : (μ₃.toProbabilityMeasure : Measure X) B₃ᶜ = 0)
    (ε : ℝ) :
    dist (threeBlockEndpoint μ₁ μ₂ ε) (threeBlockEndpoint μ₁ μ₃ ε) =
      Real.arccos (Real.cos ε ^ 2) := by
  rw [SHKMeasure.dist_eq_arccos,
    threeBlock_hkDistance_sq hB₁ hB₂ hB₃ h12 h13 h23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ ε]
  congr 1
  linarith [Real.sin_sq_add_cos_sq ε]

omit [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem ae_positive_mem_of_marginal_compl_zero {S : Set X} (hS : MeasurableSet S)
    {Ω : Type*} [MeasurableSpace Ω] (γ : FiniteMeasure Ω)
    {m : Ω → PhysicalCone X × PhysicalCone X} (hm : Measurable m)
    {μ ν : HKMeasure X} (h : AdmissiblePlan μ ν (γ.map m)) :
    (∀ᵐ z ∂(γ : Measure Ω), (μ.toFiniteMeasure : Measure X) Sᶜ = 0 →
      (m z).1 = apex ∨ ∃ p, (m z).1 = positive p ∧ p.1 ∈ S) ∧
    (∀ᵐ z ∂(γ : Measure Ω), (ν.toFiniteMeasure : Measure X) Sᶜ = 0 →
      (m z).2 = apex ∨ ∃ q, (m z).2 = positive q ∧ q.1 ∈ S) := by
  constructor
  · by_cases hμ : (μ.toFiniteMeasure : Measure X) Sᶜ = 0
    · have hi : (∫⁻ z, ENNReal.ofReal (radiusOver Sᶜ (m z).1 ^ 2) ∂(γ : Measure Ω)) = 0 := by
        have h1 := lintegral_coord_radiusOver_sq hS.compl 0 (γ.map m)
        rw [h.1, hμ] at h1
        change (∫⁻ p, ENNReal.ofReal (radiusOver Sᶜ p.1 ^ 2) ∂((γ : Measure Ω).map m)) = 0 at h1
        have hmeas : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
            ENNReal.ofReal (radiusOver Sᶜ p.1 ^ 2)) :=
          (((measurable_radiusOver hS.compl).comp measurable_fst).pow_const 2).ennreal_ofReal
        rwa [lintegral_map hmeas hm] at h1
      have hmeas' : Measurable (fun z : Ω ↦ ENNReal.ofReal (radiusOver Sᶜ (m z).1 ^ 2)) :=
        (((measurable_radiusOver hS.compl).comp (measurable_fst.comp hm)).pow_const 2).ennreal_ofReal
      have hae := (lintegral_eq_zero_iff hmeas').mp hi
      filter_upwards [hae] with z hz _
      rcases h1 : (m z).1 with ⟨_ | p⟩
      · exact Or.inl rfl
      · right
        refine ⟨p, rfl, ?_⟩
        by_contra hn
        have hr : radiusOver Sᶜ (positive p) = p.2.1 := by
          simp [radiusOver, linearTest, positive, hn]
        change ENNReal.ofReal (radiusOver Sᶜ (m z).1 ^ 2) = 0 at hz
        rw [h1] at hz
        change ENNReal.ofReal (radiusOver Sᶜ (positive p) ^ 2) = 0 at hz
        rw [hr, ENNReal.ofReal_eq_zero] at hz
        exact not_lt_of_ge hz (sq_pos_of_pos p.2.2)
    · exact Eventually.of_forall fun _ h' ↦ (hμ h').elim
  · by_cases hν : (ν.toFiniteMeasure : Measure X) Sᶜ = 0
    · have hi : (∫⁻ z, ENNReal.ofReal (radiusOver Sᶜ (m z).2 ^ 2) ∂(γ : Measure Ω)) = 0 := by
        have h1 := lintegral_coord_radiusOver_sq hS.compl 1 (γ.map m)
        rw [h.2, hν] at h1
        change (∫⁻ p, ENNReal.ofReal (radiusOver Sᶜ p.2 ^ 2) ∂((γ : Measure Ω).map m)) = 0 at h1
        have hmeas : Measurable (fun p : PhysicalCone X × PhysicalCone X ↦
            ENNReal.ofReal (radiusOver Sᶜ p.2 ^ 2)) :=
          (((measurable_radiusOver hS.compl).comp measurable_snd).pow_const 2).ennreal_ofReal
        rwa [lintegral_map hmeas hm] at h1
      have hmeas' : Measurable (fun z : Ω ↦ ENNReal.ofReal (radiusOver Sᶜ (m z).2 ^ 2)) :=
        (((measurable_radiusOver hS.compl).comp (measurable_snd.comp hm)).pow_const 2).ennreal_ofReal
      have hae := (lintegral_eq_zero_iff hmeas').mp hi
      filter_upwards [hae] with z hz _
      rcases h2 : (m z).2 with ⟨_ | q⟩
      · exact Or.inl rfl
      · right
        refine ⟨q, rfl, ?_⟩
        by_contra hn
        have hr : radiusOver Sᶜ (positive q) = q.2.1 := by
          simp [radiusOver, linearTest, positive, hn]
        change ENNReal.ofReal (radiusOver Sᶜ (m z).2 ^ 2) = 0 at hz
        rw [h2] at hz
        change ENNReal.ofReal (radiusOver Sᶜ (positive q) ^ 2) = 0 at hz
        rw [hr, ENNReal.ofReal_eq_zero] at hz
        exact not_lt_of_ge hz (sq_pos_of_pos q.2.2)
    · exact Eventually.of_forall fun _ h' ↦ (hν h').elim

omit [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem cone_midpoint_apex_right {p m : PhysicalCone X}
    (hm : 2 * (dist p m ^ 2 + dist m apex ^ 2) = dist p apex ^ 2) :
    m = PhysicalCone.scale (1 / 2 : ℝ≥0) p := by
  have hbal := costSq_scale_two (1 / 2 : ℝ≥0) 1 p m
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  simp only [NNReal.coe_one, scale_one, mul_one, one_pow, one_mul] at hbal
  rw [PhysicalCone.dist_sq, PhysicalCone.dist_sq, PhysicalCone.dist_sq,
    costSq_apex_right m, costSq_apex_right p] at hm
  have h1 : costSq (PhysicalCone.scale (1 / 2 : ℝ≥0) p) m = 0 := by
    have hnn : 0 ≤ costSq (PhysicalCone.scale (1 / 2 : ℝ≥0) p) m := costSq_nonneg _ _
    have hbal' : costSq (PhysicalCone.scale (1 / 2 : ℝ≥0) p) m +
        (1 / 2 : ℝ) * (radius p ^ 2 + radius m ^ 2) =
        (1 / 2 : ℝ) * costSq p m + (1 / 2 : ℝ) ^ 2 * radius p ^ 2 + radius m ^ 2 := by
      simpa only [hhalf] using hbal
    linarith
  have hd : dist (PhysicalCone.scale (1 / 2 : ℝ≥0) p) m = 0 := by
    rw [← sq_eq_zero_iff, PhysicalCone.dist_sq]
    exact h1
  exact (dist_eq_zero.mp hd).symm

omit [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem cone_midpoint_apex_left {m q : PhysicalCone X}
    (hm : 2 * (dist apex m ^ 2 + dist m q ^ 2) = dist apex q ^ 2) :
    m = PhysicalCone.scale (1 / 2 : ℝ≥0) q := by
  apply cone_midpoint_apex_right
  rw [dist_comm q m, dist_comm m apex, dist_comm q apex]
  linarith

omit [MeasurableSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X] in
private theorem cone_midpoint_diag {p m : PhysicalCone X}
    (hm : 2 * (dist p m ^ 2 + dist m p ^ 2) = dist p p ^ 2) : m = p := by
  rw [dist_comm p m, dist_self] at hm
  exact dist_eq_zero.mp (by nlinarith [sq_nonneg (dist m p)])

/-- `[on actual measures]` **Uniqueness of the 3-block `HK` midpoint.**
Every `HK` metric midpoint of `threeBlockEndpoint μ₁ μ₂ ε` and `threeBlockEndpoint μ₁ μ₃ ε` equals
`threeBlockMidHK μ₁ μ₂ μ₃ ε`. -/
theorem threeBlock_hk_midpoint_unique {B₁ B₂ B₃ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hB₃ : MeasurableSet B₃)
    (h12 : ∀ x ∈ B₁, ∀ y ∈ B₂, Real.pi / 2 < dist x y)
    (h13 : ∀ x ∈ B₁, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (h23 : ∀ x ∈ B₂, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (μ₁ μ₂ μ₃ : SHKMeasure X)
    (hμ₁ : (μ₁.toProbabilityMeasure : Measure X) B₁ᶜ = 0)
    (hμ₂ : (μ₂.toProbabilityMeasure : Measure X) B₂ᶜ = 0)
    (hμ₃ : (μ₃.toProbabilityMeasure : Measure X) B₃ᶜ = 0)
    (ε : ℝ) {η : HKMeasure X}
    (h₀ : hkDistance (threeBlockEndpoint μ₁ μ₂ ε).toHKMeasure η =
      hkDistance (threeBlockEndpoint μ₁ μ₂ ε).toHKMeasure
        (threeBlockEndpoint μ₁ μ₃ ε).toHKMeasure / 2)
    (h₁ : hkDistance η (threeBlockEndpoint μ₁ μ₃ ε).toHKMeasure =
      hkDistance (threeBlockEndpoint μ₁ μ₂ ε).toHKMeasure
        (threeBlockEndpoint μ₁ μ₃ ε).toHKMeasure / 2) :
    η = threeBlockMidHK μ₁ μ₂ μ₃ ε := by
  let ν₀ := threeBlockEndpoint μ₁ μ₂ ε
  let ν₁ := threeBlockEndpoint μ₁ μ₃ ε
  let a : ℝ≥0 := (Real.cos ε ^ 2).toNNReal
  let b : ℝ≥0 := (Real.sin ε ^ 2).toNNReal
  have hd12 : Disjoint B₁ B₂ := disjoint_of_pi_div_two_lt_dist h12
  have hd13 : Disjoint B₁ B₃ := disjoint_of_pi_div_two_lt_dist h13
  have hd23 : Disjoint B₂ B₃ := disjoint_of_pi_div_two_lt_dist h23
  have hν₀_12 : (ν₀.toHKMeasure.toFiniteMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 := by
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) (B₁ ∪ B₂)ᶜ = 0
    have h1 : (μ₁.toProbabilityMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inl hB)) hμ₁
    have h2 : (μ₂.toProbabilityMeasure : Measure X) (B₁ ∪ B₂)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inr hB)) hμ₂
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h1, h2, smul_zero, smul_zero,
      add_zero]
  have hν₁_13 : (ν₁.toHKMeasure.toFiniteMeasure : Measure X) (B₁ ∪ B₃)ᶜ = 0 := by
    change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)) (B₁ ∪ B₃)ᶜ = 0
    have h1 : (μ₁.toProbabilityMeasure : Measure X) (B₁ ∪ B₃)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inl hB)) hμ₁
    have h3 : (μ₃.toProbabilityMeasure : Measure X) (B₁ ∪ B₃)ᶜ = 0 :=
      measure_mono_null (fun x hx hB ↦ hx (Or.inr hB)) hμ₃
    rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, h1, h3, smul_zero, smul_zero,
      add_zero]
  obtain ⟨γ, had₀₁, had₁₂, houter, _, _, hcost, hmid⟩ :=
    exists_optimal_midpoint_coneTriple h₀ h₁
  let P := (PhysicalCone X × PhysicalCone X) × PhysicalCone X
  let f₀₂ : P → PhysicalCone X × PhysicalCone X := fun z ↦ (z.1.1, z.2)
  let f₁₂ : P → PhysicalCone X × PhysicalCone X := fun z ↦ (z.1.2, z.2)
  have hm₀₂ : Measurable f₀₂ := (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hm₁₂ : Measurable f₁₂ := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have hlong : ∀ᵐ z ∂(γ : Measure P), (z.1.1, z.2) ∉ ConePair.longPairs X := by
    have hl := measure_eq_zero_iff_ae_notMem.mp
      ((houter.optimal_iff_halfOptimal_and_longPairs_null.mp hcost).2)
    exact ae_of_ae_map hm₀₂.aemeasurable hl
  have hsupp0 : ∀ᵐ z ∂(γ : Measure P),
      z.1.1 = apex ∨ ∃ p, z.1.1 = positive p ∧ p.1 ∈ B₁ ∪ B₂ := by
    filter_upwards [(ae_positive_mem_of_marginal_compl_zero (hB₁.union hB₂) γ hm₀₂ houter).1] with z hz
    exact hz hν₀_12
  have hsupp2 : ∀ᵐ z ∂(γ : Measure P),
      z.2 = apex ∨ ∃ q, z.2 = positive q ∧ q.1 ∈ B₁ ∪ B₃ := by
    filter_upwards [(ae_positive_mem_of_marginal_compl_zero (hB₁.union hB₃) γ hm₀₂ houter).2] with z hz
    exact hz hν₁_13
  let L : P → ℝ≥0∞ := fun z ↦
    liftTest (B₂.indicator (fun _ ↦ (1 : ℝ≥0∞))) z.1.1 +
      liftTest (B₃.indicator (fun _ ↦ (1 : ℝ≥0∞))) z.2
  have hL_le : L ≤ᵐ[(γ : Measure P)] fun z ↦ cost z.1.1 z.2 := by
    filter_upwards [hsupp0, hsupp2, hlong] with z hz0 hz2 hnl
    rcases hz0 with h0 | ⟨p, h0, hp⟩
    · rcases hz2 with h2 | ⟨q, h2, hq⟩
      · simp [L, h0, h2, cost, costSq]
      · rcases hq with hq1 | hq3
        · have hq3' : q.1 ∉ B₃ := Set.disjoint_left.mp hd13 hq1
          simp [L, h0, h2, hq3']
        · simp [L, h0, h2, hq3, cost, costSq_apex_left]
    · rcases hz2 with h2 | ⟨q, h2, hq⟩
      · rcases hp with hp1 | hp2
        · have hp2' : p.1 ∉ B₂ := Set.disjoint_left.mp hd12 hp1
          simp [L, h0, h2, hp2']
        · simp [L, h0, h2, hp2, cost, costSq_apex_right]
      · rcases hp with hp1 | hp2
        · rcases hq with hq1 | hq3
          · have hp2' : p.1 ∉ B₂ := Set.disjoint_left.mp hd12 hp1
            have hq3' : q.1 ∉ B₃ := Set.disjoint_left.mp hd13 hq1
            simp [L, h0, h2, hp2', hq3']
          · rw [h0, h2] at hnl
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr (h13 p.1 hp1 q.1 hq3))).elim
        · rcases hq with hq1 | hq3
          · rw [h0, h2] at hnl
            have hgt : Real.pi / 2 < dist p.1 q.1 := by rw [dist_comm]; exact h12 q.1 hq1 p.1 hp2
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr hgt)).elim
          · rw [h0, h2] at hnl
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr (h23 p.1 hp2 q.1 hq3))).elim
  have hleft_int (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, liftTest f z.1.1 ∂(γ : Measure P) =
        ∫⁻ x, f x ∂(ν₀.toHKMeasure.toFiniteMeasure : Measure X) := by
    rw [← houter.1, lintegral_homogeneousMarginalAt 0 _ hf]
    change _ = ∫⁻ p : PhysicalCone X × PhysicalCone X, liftTest f p.1 ∂((γ : Measure P).map f₀₂)
    exact (lintegral_map (f := fun p : PhysicalCone X × PhysicalCone X ↦ liftTest f p.1)
      ((measurable_liftTest hf).comp measurable_fst) hm₀₂).symm
  have hright_int (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, liftTest f z.2 ∂(γ : Measure P) =
        ∫⁻ x, f x ∂(ν₁.toHKMeasure.toFiniteMeasure : Measure X) := by
    rw [← houter.2, lintegral_homogeneousMarginalAt 1 _ hf]
    change _ = ∫⁻ p : PhysicalCone X × PhysicalCone X, liftTest f p.2 ∂((γ : Measure P).map f₀₂)
    exact (lintegral_map (f := fun p : PhysicalCone X × PhysicalCone X ↦ liftTest f p.2)
      ((measurable_liftTest hf).comp measurable_snd) hm₀₂).symm
  have hmid_int (f : X → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z, liftTest f z.1.2 ∂(γ : Measure P) =
        ∫⁻ x, f x ∂(η.toFiniteMeasure : Measure X) := by
    rw [← had₁₂.1, lintegral_homogeneousMarginalAt 0 _ hf]
    change _ = ∫⁻ p : PhysicalCone X × PhysicalCone X, liftTest f p.1 ∂((γ : Measure P).map f₁₂)
    exact (lintegral_map (f := fun p : PhysicalCone X × PhysicalCone X ↦ liftTest f p.1)
      ((measurable_liftTest hf).comp measurable_fst) hm₁₂).symm
  have hL_int : (∫⁻ z, L z ∂(γ : Measure P)) = ENNReal.ofReal (2 * Real.sin ε ^ 2) := by
    have hm1 : Measurable (fun z : P ↦ liftTest (B₂.indicator (fun _ ↦ (1 : ℝ≥0∞))) z.1.1) :=
      (measurable_liftTest (measurable_const.indicator hB₂)).comp (measurable_fst.comp measurable_fst)
    dsimp only [L]
    rw [lintegral_add_left hm1,
      hleft_int _ (measurable_const.indicator hB₂),
      hright_int _ (measurable_const.indicator hB₃),
      lintegral_indicator hB₂, lintegral_indicator hB₃,
      lintegral_const, lintegral_const, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
      one_mul, one_mul]
    have hν₀_B2 : (ν₀.toHKMeasure.toFiniteMeasure : Measure X) B₂ = ENNReal.ofReal (Real.sin ε ^ 2) := by
      change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
        (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) B₂ = _
      have h1 : (μ₁.toProbabilityMeasure : Measure X) B₂ = 0 := measure_of_carrier_disjoint hd12 hμ₁
      have h2 : (μ₂.toProbabilityMeasure : Measure X) B₂ = 1 := by
        have htot := measure_add_measure_compl (μ := (μ₂.toProbabilityMeasure : Measure X)) hB₂
        rw [hμ₂, add_zero, measure_univ] at htot; exact htot
      simp [h1, h2, b, ENNReal.ofReal]
    have hν₁_B3 : (ν₁.toHKMeasure.toFiniteMeasure : Measure X) B₃ = ENNReal.ofReal (Real.sin ε ^ 2) := by
      change ((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
        (b : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)) B₃ = _
      have h1 : (μ₁.toProbabilityMeasure : Measure X) B₃ = 0 := measure_of_carrier_disjoint hd13 hμ₁
      have h3 : (μ₃.toProbabilityMeasure : Measure X) B₃ = 1 := by
        have htot := measure_add_measure_compl (μ := (μ₃.toProbabilityMeasure : Measure X)) hB₃
        rw [hμ₃, add_zero, measure_univ] at htot; exact htot
      simp [h1, h3, b, ENNReal.ofReal]
    rw [hν₀_B2, hν₁_B3, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), two_mul]
  have hcost_int : (∫⁻ z, cost z.1.1 z.2 ∂(γ : Measure P)) = ENNReal.ofReal (2 * Real.sin ε ^ 2) := by
    have h1 : (∫⁻ z, cost z.1.1 z.2 ∂(γ : Measure P)) = conePlanCost (γ.map f₀₂) := by
      rw [conePlanCost_map γ hm₀₂]
    rw [h1, hcost, ← hkDistance_sq,
      threeBlock_hkDistance_sq hB₁ hB₂ hB₃ h12 h13 h23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ ε]
  have hL_eq : L =ᵐ[(γ : Measure P)] fun z ↦ cost z.1.1 z.2 :=
    ae_eq_of_ae_le_of_lintegral_le hL_le (hL_int ▸ ENNReal.ofReal_ne_top)
      (measurable_cost.comp hm₀₂).aemeasurable (hcost_int.trans hL_int.symm).le
  apply HKMeasure.equiv.injective
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext_of_lintegral
  intro f hf
  change ∫⁻ x, f x ∂(η.toFiniteMeasure : Measure X) =
    ∫⁻ x, f x ∂((threeBlockMidHK μ₁ μ₂ μ₃ ε).toFiniteMeasure : Measure X)
  rw [← hmid_int f hf]
  have hpt : ∀ᵐ z ∂(γ : Measure P),
      liftTest f z.1.2 =
        liftTest (B₁.indicator f) z.1.1 +
          ENNReal.ofReal (1 / 4) * liftTest (B₂.indicator f) z.1.1 +
          ENNReal.ofReal (1 / 4) * liftTest (B₃.indicator f) z.2 := by
    filter_upwards [hsupp0, hsupp2, hlong, hL_eq, hmid] with z hz0 hz2 hnl hEq hm
    have hq_scale (p : PhysicalCone X) :
        liftTest f (PhysicalCone.scale (1 / 2 : ℝ≥0) p) = ENNReal.ofReal (1 / 4) * liftTest f p := by
      rw [liftTest_scale f (by norm_num : (0 : ℝ) ≤ (1 / 2 : ℝ≥0))]
      norm_num
    rcases hz0 with h0 | ⟨p, h0, hp⟩
    · rcases hz2 with h2 | ⟨q, h2, hq⟩
      · rw [h0, h2] at hm
        have hz1 : z.1.2 = apex := cone_midpoint_diag hm
        simp [h0, h2, hz1]
      · rcases hq with hq1 | hq3
        · have hq3' : q.1 ∉ B₃ := Set.disjoint_left.mp hd13 hq1
          have hzero : ENNReal.ofReal (q.2.1 ^ 2) = 0 := by
            have := hEq.symm
            simpa [L, h0, h2, hq3', cost, costSq_apex_left] using this
          rw [ENNReal.ofReal_eq_zero] at hzero
          exact (not_lt_of_ge hzero (sq_pos_of_pos q.2.2)).elim
        · rw [h0] at hm
          have hz1 : z.1.2 = PhysicalCone.scale (1 / 2 : ℝ≥0) z.2 := cone_midpoint_apex_left hm
          rw [hz1, hq_scale, h0, h2]
          simp [hq3]
    · rcases hz2 with h2 | ⟨q, h2, hq⟩
      · rcases hp with hp1 | hp2
        · have hp2' : p.1 ∉ B₂ := Set.disjoint_left.mp hd12 hp1
          have hzero : ENNReal.ofReal (p.2.1 ^ 2) = 0 := by
            have := hEq.symm
            simpa [L, h0, h2, hp2', cost, costSq_apex_right] using this
          rw [ENNReal.ofReal_eq_zero] at hzero
          exact (not_lt_of_ge hzero (sq_pos_of_pos p.2.2)).elim
        · rw [h2] at hm
          have hz1 : z.1.2 = PhysicalCone.scale (1 / 2 : ℝ≥0) z.1.1 := cone_midpoint_apex_right hm
          have hp1' : p.1 ∉ B₁ := Set.disjoint_left.mp hd12.symm hp2
          rw [hz1, hq_scale, h0, h2]
          simp [hp1', hp2]
      · rcases hp with hp1 | hp2
        · rcases hq with hq1 | hq3
          · have hp2' : p.1 ∉ B₂ := Set.disjoint_left.mp hd12 hp1
            have hq3' : q.1 ∉ B₃ := Set.disjoint_left.mp hd13 hq1
            have hcost0 : cost z.1.1 z.2 = 0 := by
              have := hEq.symm
              simpa [L, h0, h2, hp2', hq3'] using this
            have hd0 : dist z.1.1 z.2 = 0 := by
              rw [← sq_eq_zero_iff, PhysicalCone.dist_sq]
              exact ENNReal.ofReal_eq_zero.mp hcost0 |>.antisymm (costSq_nonneg _ _)
            have hpq : z.1.1 = z.2 := dist_eq_zero.mp hd0
            rw [← hpq] at hm
            have hz1 : z.1.2 = z.1.1 := cone_midpoint_diag hm
            rw [hz1, ← hpq, h0]
            simp [hp1, hp2', Set.disjoint_left.mp hd13 hp1]
          · rw [h0, h2] at hnl
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr (h13 p.1 hp1 q.1 hq3))).elim
        · rcases hq with hq1 | hq3
          · rw [h0, h2] at hnl
            have hgt : Real.pi / 2 < dist p.1 q.1 := by rw [dist_comm]; exact h12 q.1 hq1 p.1 hp2
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr hgt)).elim
          · rw [h0, h2] at hnl
            exact (hnl ((ConePair.positive_mem_longPairs_iff p q).mpr (h23 p.1 hp2 q.1 hq3))).elim
  rw [lintegral_congr_ae hpt]
  have hm1 : Measurable (fun z : P ↦ liftTest (B₁.indicator f) z.1.1) :=
    (measurable_liftTest (hf.indicator hB₁)).comp (measurable_fst.comp measurable_fst)
  have hm2 : Measurable (fun z : P ↦ ENNReal.ofReal (1 / 4) * liftTest (B₂.indicator f) z.1.1) :=
    measurable_const.mul ((measurable_liftTest (hf.indicator hB₂)).comp (measurable_fst.comp measurable_fst))
  have hm12 : Measurable (fun z : P ↦
      liftTest (B₁.indicator f) z.1.1 + ENNReal.ofReal (1 / 4) * liftTest (B₂.indicator f) z.1.1) :=
    hm1.add hm2
  rw [lintegral_add_left hm12, lintegral_add_left hm1,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    hleft_int _ (hf.indicator hB₁), hleft_int _ (hf.indicator hB₂), hright_int _ (hf.indicator hB₃)]
  have hI1 : ∫⁻ x, B₁.indicator f x ∂(ν₀.toHKMeasure.toFiniteMeasure : Measure X) =
      (a : ℝ≥0∞) * ∫⁻ x, f x ∂(μ₁.toProbabilityMeasure : Measure X) := by
    change ∫⁻ x, B₁.indicator f x ∂((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_indicator hB₁, lintegral_indicator hB₁,
      Measure.restrict_eq_zero.mpr (measure_of_carrier_disjoint hd12.symm hμ₂), lintegral_zero_measure,
      smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₁)]
  have hI2 : ∫⁻ x, B₂.indicator f x ∂(ν₀.toHKMeasure.toFiniteMeasure : Measure X) =
      (b : ℝ≥0∞) * ∫⁻ x, f x ∂(μ₂.toProbabilityMeasure : Measure X) := by
    change ∫⁻ x, B₂.indicator f x ∂((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_indicator hB₂, lintegral_indicator hB₂,
      Measure.restrict_eq_zero.mpr (measure_of_carrier_disjoint hd12 hμ₁), lintegral_zero_measure,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₂)]
  have hI3 : ∫⁻ x, B₃.indicator f x ∂(ν₁.toHKMeasure.toFiniteMeasure : Measure X) =
      (b : ℝ≥0∞) * ∫⁻ x, f x ∂(μ₃.toProbabilityMeasure : Measure X) := by
    change ∫⁻ x, B₃.indicator f x ∂((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      (b : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)) = _
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_indicator hB₃, lintegral_indicator hB₃,
      Measure.restrict_eq_zero.mpr (measure_of_carrier_disjoint hd13 hμ₁), lintegral_zero_measure,
      smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
      Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hμ₃)]
  rw [hI1, hI2, hI3]
  change _ = ∫⁻ x, f x ∂(((a : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
    (((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X))) +
    (((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)))
  rw [lintegral_add_measure, lintegral_add_measure,
    lintegral_smul_measure, lintegral_smul_measure, lintegral_smul_measure]
  have hq_eq : ENNReal.ofReal (1 / 4) * (b : ℝ≥0∞) = ((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) := by
    dsimp only [b]
    change ENNReal.ofReal (1 / 4) * ENNReal.ofReal (Real.sin ε ^ 2) =
      ENNReal.ofReal (Real.sin ε ^ 2 / 4)
    rw [← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    ring
  simp only [smul_eq_mul, ← mul_assoc, hq_eq]

/-- `[on actual measures]` **Uniqueness of the 3-block `SHK` midpoint.**
For every `ε ∈ (0, π / 2)` and pairwise `(> π / 2)`-separated measurable carriers `B₁, B₂, B₃`,
every canonical `SHK` geodesic `σ` between `threeBlockEndpoint μ₁ μ₂ ε` and
`threeBlockEndpoint μ₁ μ₃ ε` satisfies `σ (1 / 2) = threeBlockMidSHK μ₁ μ₂ μ₃ ε`. -/
theorem threeBlock_shk_midpoint_unique {B₁ B₂ B₃ : Set X}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hB₃ : MeasurableSet B₃)
    (h12 : ∀ x ∈ B₁, ∀ y ∈ B₂, Real.pi / 2 < dist x y)
    (h13 : ∀ x ∈ B₁, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (h23 : ∀ x ∈ B₂, ∀ y ∈ B₃, Real.pi / 2 < dist x y)
    (μ₁ μ₂ μ₃ : SHKMeasure X)
    (hμ₁ : (μ₁.toProbabilityMeasure : Measure X) B₁ᶜ = 0)
    (hμ₂ : (μ₂.toProbabilityMeasure : Measure X) B₂ᶜ = 0)
    (hμ₃ : (μ₃.toProbabilityMeasure : Measure X) B₃ᶜ = 0)
    {ε : ℝ} (hε0 : 0 < ε) (hεπ : ε < Real.pi / 2)
    {σ : ℝ → SHKMeasure X}
    (hσ : IsGeodesicBetween σ (threeBlockEndpoint μ₁ μ₂ ε) (threeBlockEndpoint μ₁ μ₃ ε)) :
    σ (1 / 2) = threeBlockMidSHK μ₁ μ₂ μ₃ ε := by
  let : Nonempty X := SHKMeasure.nonempty_iff.mp ⟨μ₁⟩
  let ν₀ := threeBlockEndpoint μ₁ μ₂ ε
  let ν₁ := threeBlockEndpoint μ₁ μ₃ ε
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  have hne : ν₀ ≠ ν₁ := by
    intro heq
    have hsq := threeBlock_hkDistance_sq hB₁ hB₂ hB₃ h12 h13 h23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ ε
    change hkDistance ν₀.toHKMeasure ν₁.toHKMeasure ^ 2 = 2 * Real.sin ε ^ 2 at hsq
    rw [heq, hkDistance_self, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    nlinarith [sq_pos_of_pos hsin_pos]
  obtain ⟨γ, hγ, hrep⟩ := shk_lift_to_hk_geodesic hne hσ
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hrep_half := hrep (1 / 2) hhalf
  have hparam : UnitChord.parameter (dist ν₀ ν₁) (1 / 2) = 1 / 2 := by
    simp [UnitChord.parameter, UnitChord.angle]
  rw [hparam] at hrep_half
  have h0_mid : hkDistance ν₀.toHKMeasure (γ (1 / 2)) =
      hkDistance ν₀.toHKMeasure ν₁.toHKMeasure / 2 := by
    have h := hγ.1.dist_zero_left hhalf
    rw [hγ.2.1, hγ.2.2, HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance] at h
    linarith
  have h1_mid : hkDistance (γ (1 / 2)) ν₁.toHKMeasure =
      hkDistance ν₀.toHKMeasure ν₁.toHKMeasure / 2 := by
    have h := hγ.1.dist_one_right hhalf
    rw [hγ.2.1, hγ.2.2, HKMeasure.dist_eq_hkDistance, HKMeasure.dist_eq_hkDistance] at h
    linarith
  have hγ_mid : γ (1 / 2) = threeBlockMidHK μ₁ μ₂ μ₃ ε :=
    threeBlock_hk_midpoint_unique hB₁ hB₂ hB₃ h12 h13 h23 μ₁ μ₂ μ₃ hμ₁ hμ₂ hμ₃ ε h0_mid h1_mid
  rw [hγ_mid, SHKMeasure.metricCone_scale] at hrep_half
  let r : ℝ := UnitChord.radius (dist ν₀ ν₁) (1 / 2)
  let M : ℝ := 1 - Real.sin ε ^ 2 / 2
  have hM_pos : 0 < M := by dsimp only [M]; linarith [Real.sin_sq_le_one ε]
  have hmeas_eq : ((r ^ 2).toNNReal : ℝ≥0∞) • ((σ (1 / 2)).toProbabilityMeasure : Measure X) =
      (((Real.cos ε ^ 2).toNNReal : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
        ((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) +
        ((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X) := by
    have h := congrArg (fun m : HKMeasure X ↦ (m.toFiniteMeasure : Measure X)) hrep_half
    exact h
  have hr2_eq : ((r ^ 2).toNNReal : ℝ≥0∞) = ENNReal.ofReal M := by
    have hu := congrArg (fun m : Measure X ↦ m Set.univ) hmeas_eq
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one] at hu
    rw [hu]
    change ENNReal.ofReal (Real.cos ε ^ 2) + ENNReal.ofReal (Real.sin ε ^ 2 / 4) +
      ENNReal.ofReal (Real.sin ε ^ 2 / 4) = ENNReal.ofReal M
    rw [← ENNReal.ofReal_add (sq_nonneg _) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    dsimp only [M]
    linarith [Real.sin_sq_add_cos_sq ε]
  apply SHKMeasure.equiv.injective
  apply ProbabilityMeasure.toMeasure_injective
  change ((σ (1 / 2)).toProbabilityMeasure : Measure X) =
    (((Real.cos ε ^ 2 / M).toNNReal : ℝ≥0∞) • (μ₁.toProbabilityMeasure : Measure X) +
      ((Real.sin ε ^ 2 / (4 * M)).toNNReal : ℝ≥0∞) • (μ₂.toProbabilityMeasure : Measure X)) +
      ((Real.sin ε ^ 2 / (4 * M)).toNNReal : ℝ≥0∞) • (μ₃.toProbabilityMeasure : Measure X)
  have hM_inv : (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal M = 1 :=
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top
  have hscale := congrArg (fun m : Measure X ↦ (ENNReal.ofReal M)⁻¹ • m) hmeas_eq
  simp only [hr2_eq, smul_smul, hM_inv, one_smul, smul_add] at hscale
  rw [hscale]
  have hcoeff1 : (ENNReal.ofReal M)⁻¹ * ((Real.cos ε ^ 2).toNNReal : ℝ≥0∞) =
      ((Real.cos ε ^ 2 / M).toNNReal : ℝ≥0∞) := by
    change (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal (Real.cos ε ^ 2) =
      ENNReal.ofReal (Real.cos ε ^ 2 / M)
    rw [← ENNReal.ofReal_inv_of_pos hM_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
    congr 1
    ring
  have hcoeff2 : (ENNReal.ofReal M)⁻¹ * ((Real.sin ε ^ 2 / 4).toNNReal : ℝ≥0∞) =
      ((Real.sin ε ^ 2 / (4 * M)).toNNReal : ℝ≥0∞) := by
    change (ENNReal.ofReal M)⁻¹ * ENNReal.ofReal (Real.sin ε ^ 2 / 4) =
      ENNReal.ofReal (Real.sin ε ^ 2 / (4 * M))
    rw [← ENNReal.ofReal_inv_of_pos hM_pos, ← ENNReal.ofReal_mul (inv_nonneg.mpr hM_pos.le)]
    congr 1
    ring
  rw [hcoeff1, hcoeff2]

end ThreeBlock

end EVIPaper.E6
