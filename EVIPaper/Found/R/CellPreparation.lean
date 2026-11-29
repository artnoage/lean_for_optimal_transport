module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.CellAverageConvergence
public import EVIPaper.Found.M.PositiveMeshPartition
public import EVIPaper.Found.R.CellAverageEnergy
public import EVIPaper.Found.R.EnergyLowerSemicontinuity
public import EVIPaper.Found.R.PositiveDensityMix

/-! Author: codex. Narrow and energy convergence of positive-density cell approximations. -/

@[expose] public section
namespace EVIPaper

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-- Reference weight in the approximation, positive and tending to zero. -/
noncomputable def recoveryMixWeight (n : ℕ) : ℝ≥0 := 1 / (((n + 1 : ℕ) : ℝ≥0) + 1)

theorem recoveryMixWeight_pos (n : ℕ) : 0 < recoveryMixWeight n := by
  unfold recoveryMixWeight
  positivity

theorem recoveryMixWeight_lt_one (n : ℕ) : recoveryMixWeight n < 1 := by
  apply (div_lt_one (by positivity : 0 < ((n + 1 : ℕ) : ℝ≥0) + 1)).mpr
  simp

theorem recoveryMixWeight_le_one (n : ℕ) : recoveryMixWeight n ≤ 1 :=
  (recoveryMixWeight_lt_one n).le

theorem tendsto_recoveryMixWeight : Tendsto recoveryMixWeight atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)).comp (tendsto_add_atTop_nat 1)

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- An upper bound for all the cell-average densities of one finite partition. -/
noncomputable def cellWeightBound (p : PositiveCellPartition m) (μ : FiniteMeasure X) : ℝ :=
  ∑ i, (p.weight μ.toMeasure i).toReal

theorem weight_le_cellWeightBound (p : PositiveCellPartition m) (μ : FiniteMeasure X)
    (i : Fin p.size) : (p.weight μ.toMeasure i).toReal ≤ cellWeightBound p μ :=
  Finset.single_le_sum (fun j _ ↦ ENNReal.toReal_nonneg (a := p.weight μ.toMeasure j))
    (Finset.mem_univ i)

variable [MetricSpace X] [BorelSpace X] [CompactSpace X] (m : Measure X)

theorem exists_recovery_partitions [m.IsOpenPosMeasure] :
    ∃ p : ℕ → PositiveCellPartition m, ∀ n i ⦃x y⦄,
      x ∈ (p n).cell i → y ∈ (p n).cell i → dist x y ≤ 1 / ((n : ℝ) + 1) := by
  choose p hp using fun n : ℕ ↦ exists_positiveCellPartition_small m (ε := 1 / ((n : ℝ) + 1))
    (by positivity)
  exact ⟨p, hp⟩

variable [IsFiniteMeasure m]

/-- Spread each cell's mass over the cell and mix in a vanishing constant reference density. -/
noncomputable def cellPreparation (μ : FiniteMeasure X) (p : ℕ → PositiveCellPartition m)
    (c : ℝ≥0) (n : ℕ) : FiniteMeasure X :=
  finiteMeasureMix (recoveryMixWeight n) ((p n).finiteAverage μ) (constantDensityFiniteMeasure c m)

/-- Before mixing, the relaxed energies of the averages already converge for every input,
including singular inputs and infinite target energy. -/
theorem tendsto_relaxedEnergy_finiteAverage_of_mesh {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E)
    (μ : FiniteMeasure X) (p : ℕ → PositiveCellPartition m) {mesh : ℕ → ℝ}
    (hlim : Tendsto mesh atTop (𝓝 0)) (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i →
      y ∈ (p n).cell i → dist x y ≤ mesh n) :
    let φ := fun v : FiniteMeasure X ↦ relaxedEnergy E hE m ⟨v⟩
      (energyNegative_ne_top_of_finite_reference hE m ⟨v⟩)
    Tendsto (fun n ↦ φ ((p n).finiteAverage μ)) atTop (𝓝 (φ μ)) := by
  intro φ
  have hv := tendsto_finiteAverage_of_mesh μ p hlim hmesh
  apply tendsto_order.mpr
  refine ⟨fun a ha ↦ hv.eventually ((LSC.lowerSemicontinuous_relaxedEnergy_narrow_finite m hE μ) a ha), ?_⟩
  intro b hb
  exact Eventually.of_forall fun n ↦
    (relaxedEnergy_cellAverage_le hE (p n) ⟨μ⟩ ⟨(p n).finiteAverage μ⟩ rfl).trans_lt hb

/-- The prepared measures have quantitative density bounds and converge in both the narrow
topology and the relaxed energy, including when the target has infinite energy. -/
theorem cellPreparation_spec {E : ℝ → ℝ} (hE : Sec2.IsEnergyDensity E) (μ : FiniteMeasure X)
    (p : ℕ → PositiveCellPartition m) (hmesh : ∀ n i ⦃x y⦄, x ∈ (p n).cell i →
      y ∈ (p n).cell i → dist x y ≤ 1 / ((n : ℝ) + 1)) (c : ℝ≥0) (u : ℕ → ℝ)
    (hw : ∀ n i, ((p n).weight μ.toMeasure i).toReal ≤ u n) :
    let y := cellPreparation m μ p c
    let φ := fun v : FiniteMeasure X ↦ relaxedEnergy E hE m ⟨v⟩
      (energyNegative_ne_top_of_finite_reference hE m ⟨v⟩)
    (∀ n, (y n).toMeasure ≪ m ∧ ∀ᵐ x ∂m,
      (recoveryMixWeight n : ℝ) * c ≤ measureDensity ⟨y n⟩ m x ∧
      measureDensity ⟨y n⟩ m x ≤ max (u n) (c : ℝ)) ∧
    Tendsto y atTop (𝓝 μ) ∧ Tendsto (fun n ↦ φ (y n)) atTop (𝓝 (φ μ)) := by
  intro y φ
  let v (n : ℕ) := (p n).finiteAverage μ
  have hd (n : ℕ) := positiveDensityMix_estimates m hE (v := ⟨v n⟩) (η := ⟨y n⟩)
    (recoveryMixWeight_le_one n) (u := u n) ((p n).average_ac μ.toMeasure)
    ((p n).ae_toReal_rnDeriv_le μ.toMeasure (hw n))
    (finiteMeasureMix_constant_toMeasure (recoveryMixWeight n) (v n) c m)
  have hy : Tendsto y atTop (𝓝 μ) := tendsto_finiteMeasureMix (constantDensityFiniteMeasure c m)
    tendsto_recoveryMixWeight (tendsto_finiteAverage_of_mesh μ p tendsto_one_div_add_atTop_nhds_zero_nat hmesh)
  refine ⟨fun n ↦ ⟨(hd n).1, (hd n).2.1⟩, hy, tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    exact hy.eventually ((LSC.lowerSemicontinuous_relaxedEnergy_narrow_finite m hE μ) a ha)
  · intro b hb
    have hfin : φ μ ≠ ⊤ := (hb.trans_le le_top).ne
    have hbot : φ μ ≠ ⊥ := relaxedEnergy_ne_bot E hE m ⟨μ⟩ _
    have hδ : Tendsto (fun n ↦ (recoveryMixWeight n : ℝ)) atTop (𝓝 0) :=
      NNReal.tendsto_coe.mpr tendsto_recoveryMixWeight
    let upper (n : ℕ) := (1 - (recoveryMixWeight n : ℝ)) * (φ μ).toReal +
      (recoveryMixWeight n : ℝ) * m.real univ * E c
    have hupper : Tendsto upper atTop (𝓝 (φ μ).toReal) := by
      simpa only [sub_zero, one_mul, zero_mul, add_zero] using
        (((tendsto_const_nhds (x := (1 : ℝ))).sub hδ).mul_const (φ μ).toReal).add
          ((hδ.mul_const (m.real univ)).mul_const (E c))
    have he : Tendsto (fun n ↦ (upper n : EReal)) atTop (𝓝 (φ μ)) := by
      simpa only [Function.comp_def, EReal.coe_toReal hfin hbot] using
        (continuous_coe_real_ereal.tendsto _).comp hupper
    filter_upwards [he.eventually (gt_mem_nhds hb)] with n hn
    have hav : φ (v n) ≤ φ μ := relaxedEnergy_cellAverage_le hE (p n) ⟨μ⟩ ⟨v n⟩ rfl
    have hreal := EReal.toReal_le_toReal hav (relaxedEnergy_ne_bot E hE m ⟨v n⟩ _) hfin
    have hweight : (0 : ℝ) ≤ 1 - (recoveryMixWeight n : ℝ) :=
      sub_nonneg.mpr (show (recoveryMixWeight n : ℝ) ≤ 1 from recoveryMixWeight_le_one n)
    exact lt_of_le_of_lt ((hd n).2.2.trans (EReal.coe_le_coe_iff.mpr
      (add_le_add (mul_le_mul_of_nonneg_left hreal hweight) le_rfl))) hn

end EVIPaper
