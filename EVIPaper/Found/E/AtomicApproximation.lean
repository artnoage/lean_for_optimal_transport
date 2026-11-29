module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Mass
public import EVIPaper.Found.M.FinitePlans

/-! Finite atomic approximations in the cone-plan HK distance. Author: codex.
The single-cell coupling and scalar-weight estimate follow antigravity's checked audit. -/

@[expose] public section

namespace EVIPaper

open MeasureTheory Filter Set PhysicalCone
open scoped Topology NNReal ENNReal

/-- Changing the weight of a fixed probability costs at most the absolute change in mass. -/
theorem hkDistance_smul_sub_sq_le {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (P : FiniteMeasure X) [IsProbabilityMeasure (P : Measure X)] (a b : ℝ≥0) :
    hkDistance ⟨a • P⟩ ⟨b • P⟩ ^ 2 ≤ |(a : ℝ) - (b : ℝ)| := by
  wlog hab : a ≤ b generalizing a b
  · rw [hkDistance_comm, abs_sub_comm]
    exact this b a (le_of_not_ge hab)
  have hb : b • P = a • P + (b - a) • P := by
    rw [← add_smul, add_tsub_cancel_of_le hab]
  have hmass : (((b - a) • P : FiniteMeasure X) : Measure X) univ = ((b - a : ℝ≥0) : ℝ≥0∞) := by
    simp
  calc
    hkDistance ⟨a • P⟩ ⟨b • P⟩ ^ 2
      = hkDistance ⟨a • P + 0⟩ ⟨a • P + (b - a) • P⟩ ^ 2 := by rw [add_zero, hb]
    _ ≤ hkDistance ⟨a • P⟩ ⟨a • P⟩ ^ 2 + hkDistance ⟨0⟩ ⟨(b - a) • P⟩ ^ 2 :=
      hkDistance_sq_add_le ⟨a • P⟩ ⟨a • P⟩ ⟨0⟩ ⟨(b - a) • P⟩
    _ = ((b : ℝ) - (a : ℝ)) := by
      rw [hkDistance_self, zero_pow two_ne_zero, zero_add, hkDistance_zero_left_sq, hmass,
        ENNReal.coe_toReal, NNReal.coe_sub hab]
    _ ≤ |(a : ℝ) - (b : ℝ)| := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab))]

/-- Coupling every unit lift to the center of a ball bounds the squared transport cost. -/
theorem hkDistance_pointMass_le_of_support_ball {X : Type*} [MeasurableSpace X] [PseudoMetricSpace X]
    (σ : FiniteMeasure X) (x₀ : X) {r : ℝ} (hr : 0 ≤ r)
    (hsupp : (σ : Measure X) {x | r < dist x x₀} = 0) :
    hkDistance ⟨σ⟩ ⟨σ.mass • FiniteMeasureOps.pointMass x₀⟩ ^ 2 ≤ r ^ 2 * (σ.mass : ℝ) := by
  let f : X → PhysicalCone X × PhysicalCone X := fun x ↦ (unitLift x, unitLift x₀)
  have hf : Measurable f := measurable_unitLift.prodMk measurable_const
  have hadm : AdmissiblePlan ⟨σ⟩ ⟨σ.mass • FiniteMeasureOps.pointMass x₀⟩ (σ.map f) := by
    constructor
    · simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, ite_true,
        Measure.map_map measurable_fst hf, Function.comp_def, homogeneousMarginal_unitLift]
    · have hconst : (σ : Measure X).map (fun _ ↦ unitLift x₀) =
          ((σ.mass • FiniteMeasureOps.pointMass x₀ : FiniteMeasure X) : Measure X).map unitLift := by
        ext s hs
        rw [Measure.map_apply measurable_const hs, Measure.map_apply measurable_unitLift hs]
        change (σ : Measure X) ((fun _ : X ↦ unitLift x₀) ⁻¹' s) =
          ((σ.mass : ℝ≥0∞) • Measure.dirac x₀) (unitLift ⁻¹' s)
        rw [Measure.smul_apply, Measure.dirac_apply' x₀ (measurable_unitLift hs)]
        by_cases hmem : unitLift x₀ ∈ s
        · simp [hmem, ← FiniteMeasure.ennreal_mass]
        · simp [hmem]
      simp only [f, homogeneousMarginalAt, FiniteMeasure.toMeasure_map, Fin.one_eq_zero_iff,
        Nat.reduceEqDiff, ite_false, Measure.map_map measurable_snd hf, Function.comp_def, hconst,
        homogeneousMarginal_unitLift]
  have hcost : conePlanCost (σ.map f) ≤ ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ := by
    calc
      conePlanCost (σ.map f) ≤ ∫⁻ x, cost (unitLift x) (unitLift x₀) ∂(σ : Measure X) :=
        lintegral_map_le (fun p : PhysicalCone X × PhysicalCone X ↦ cost p.1 p.2) hf.aemeasurable
      _ ≤ ∫⁻ _, ENNReal.ofReal (r ^ 2) ∂(σ : Measure X) := by
        apply lintegral_mono_ae
        have hae : ∀ᵐ x ∂(σ : Measure X), dist x x₀ ≤ r := by
          rw [ae_iff]
          simpa only [not_le] using hsupp
        filter_upwards [hae] with x hx
        apply ENNReal.ofReal_le_ofReal
        have hcos : 1 - min (dist x x₀) Real.pi ^ 2 / 2 ≤ Real.cos (min (dist x x₀) Real.pi) :=
          Real.one_sub_sq_div_two_le_cos
        have hmin : min (dist x x₀) Real.pi ≤ r := (min_le_left _ _).trans hx
        have hmin_nn : 0 ≤ min (dist x x₀) Real.pi := le_min dist_nonneg Real.pi_pos.le
        have hsq : min (dist x x₀) Real.pi ^ 2 ≤ r ^ 2 :=
          sq_le_sq.mpr (by rwa [abs_of_nonneg hmin_nn, abs_of_nonneg hr])
        dsimp [costSq, unitLift, positive]
        linarith
      _ = ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ := by simp
  have hle := hkCostInf_le_cost hadm |>.trans hcost
  have hfin : ENNReal.ofReal (r ^ 2) * (σ : Measure X) univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hreal := ENNReal.toReal_mono hfin hle
  simpa only [hkDistance, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sq_nonneg r), ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal] using hreal

variable {X ι : Type*} [MeasurableSpace X] [PseudoMetricSpace X]

/-- Squared HK is subadditive over any finite family of pairs of finite measures. -/
theorem hkDistance_sq_finsetSum_le (s : Finset ι) (μ ν : ι → FiniteMeasure X) :
    hkDistance ⟨∑ i ∈ s, μ i⟩ ⟨∑ i ∈ s, ν i⟩ ^ 2 ≤
      ∑ i ∈ s, hkDistance ⟨μ i⟩ ⟨ν i⟩ ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hkDistance_self]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hkDistance_sq_add_le ⟨μ i⟩ ⟨ν i⟩ ⟨_⟩ ⟨_⟩).trans (add_le_add le_rfl ih)

/-- A finite measure formed by putting weights on fixed centers. -/
noncomputable def weightedAtoms (s : Finset ι) (xs : ι → X) (w : ι → ℝ≥0) : FiniteMeasure X :=
  ∑ i ∈ s, w i • FiniteMeasureOps.pointMass (xs i)

/-- The squared cost of changing finitely many atomic weights is bounded by their ℓ¹ change. -/
theorem hkDistance_weightedAtoms_sq_le (s : Finset ι) (xs : ι → X) (a b : ι → ℝ≥0) :
    hkDistance ⟨weightedAtoms s xs a⟩ ⟨weightedAtoms s xs b⟩ ^ 2 ≤
      ∑ i ∈ s, |(a i : ℝ) - (b i : ℝ)| := by
  apply (hkDistance_sq_finsetSum_le s _ _).trans
  apply Finset.sum_le_sum
  intro i _
  let : IsProbabilityMeasure ((FiniteMeasureOps.pointMass (xs i) : FiniteMeasure X) : Measure X) :=
    Measure.dirac.isProbabilityMeasure
  exact hkDistance_smul_sub_sq_le _ _ _

/-- For disjoint cells of radius at most `r`, moving the mass of each cell to its center
and discarding the complement costs at most `r² * total mass + discarded mass`. -/
theorem hkDistance_weightedAtoms_sq_le_of_cells (μ : FiniteMeasure X) (s : Finset ι)
    (xs : ι → X) (A : ι → Set X) (hm : ∀ i, MeasurableSet (A i))
    (hd : (s : Set ι).PairwiseDisjoint A) {r : ℝ} (hr : 0 ≤ r)
    (hball : ∀ i ∈ s, A i ⊆ Metric.closedBall (xs i) r) :
    hkDistance ⟨μ⟩ ⟨weightedAtoms s xs (fun i ↦ μ (A i))⟩ ^ 2 ≤
      r ^ 2 * (μ.mass : ℝ) + (μ (⋃ i ∈ s, A i)ᶜ : ℝ) := by
  let U := ⋃ i ∈ s, A i
  have hU : MeasurableSet U := s.measurableSet_biUnion (fun i _ ↦ hm i)
  have hparts := FiniteMeasure.restrict_biUnion_finset (μ := μ) hd hm
  have hcell (i : ι) (hi : i ∈ s) :
      hkDistance ⟨μ.restrict (A i)⟩ ⟨μ (A i) • FiniteMeasureOps.pointMass (xs i)⟩ ^ 2 ≤
        r ^ 2 * (μ (A i) : ℝ) := by
    rw [← FiniteMeasure.restrict_mass μ (A i)]
    apply hkDistance_pointMass_le_of_support_ball _ _ hr
    have hae := (ae_restrict_mem (μ := (μ : Measure X)) (hm i)).mono
      (fun x hx ↦ Metric.mem_closedBall.mp (hball i hi hx))
    simpa only [ae_iff, not_le, FiniteMeasure.restrict_measure_eq] using hae
  have hsum : ∑ i ∈ s, (μ (A i) : ℝ) ≤ (μ.mass : ℝ) := by
    have h := measureReal_biUnion_finset (μ := (μ : Measure X)) hd (fun i _ ↦ hm i)
    change ∑ i ∈ s, (μ : Measure X).real (A i) ≤ _
    rw [← h]
    exact_mod_cast μ.apply_le_mass U
  have hcovered : hkDistance ⟨μ.restrict U⟩ ⟨weightedAtoms s xs (fun i ↦ μ (A i))⟩ ^ 2 ≤
      r ^ 2 * (μ.mass : ℝ) := by
    change hkDistance ⟨μ.restrict (⋃ i ∈ s, A i)⟩ _ ^ 2 ≤ _
    rw [hparts]
    exact (hkDistance_sq_finsetSum_le s _ _).trans <|
      (Finset.sum_le_sum hcell).trans <| by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have htail : hkDistance ⟨μ.restrict Uᶜ⟩ ⟨0⟩ ^ 2 = (μ Uᶜ : ℝ) := by
    rw [hkDistance_zero_right_sq]
    change (((μ.restrict Uᶜ : FiniteMeasure X) : Measure X) univ).toReal = _
    rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal, FiniteMeasure.restrict_mass]
  have h := hkDistance_sq_add_le ⟨μ.restrict U⟩
    ⟨weightedAtoms s xs (fun i ↦ μ (A i))⟩ ⟨μ.restrict Uᶜ⟩ ⟨0⟩
  simp only [FiniteMeasureOps.restrict_add_compl μ hU, add_zero, htail] at h
  exact h.trans (add_le_add hcovered le_rfl)

end EVIPaper
