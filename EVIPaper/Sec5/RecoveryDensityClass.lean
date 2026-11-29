module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.R.BoundedDensityEnergy
public import EVIPaper.Sec2.EVI

/-! Author: codex. The indexed density classes and the empty base in Lemma 5.22. -/

@[expose] public section
namespace EVIPaper.Sec5

open EVIPaper.Sec2 Filter MeasureTheory Set Topology

variable {X : Type*} [MeasurableSpace X] (m : Measure X)

/-- The density lies between the reciprocal of `j + 2` and `j + 2` almost everywhere. -/
def recoveryDensityClass [SigmaFinite m] (j : ℕ) (μ : HKMeasure X) : Prop :=
  μ.toFiniteMeasure.toMeasure ≪ m ∧ ∀ᵐ x ∂m,
    1 / ((j : ℝ) + 2) ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ (j : ℝ) + 2

/-- Widening the reciprocal density interval enlarges the recovery class. -/
theorem recoveryDensityClass_mono [SigmaFinite m] :
    Monotone (fun j ↦ {μ : HKMeasure X | recoveryDensityClass m j μ}) := by
  intro i j hij μ hμ
  have hupper : (i : ℝ) + 2 ≤ (j : ℝ) + 2 := add_le_add (by exact_mod_cast hij) le_rfl
  have hlower := one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 2) hupper
  exact ⟨hμ.1, hμ.2.mono fun _ hx ↦ ⟨hlower.trans hx.1, hx.2.trans hupper⟩⟩


/-- Any positive, bounded density belongs to one of the indexed classes. -/
theorem exists_recoveryDensityClass_of_bounds [SigmaFinite m] {μ : HKMeasure X}
    (hac : μ.toFiniteMeasure.toMeasure ≪ m)
    (h : ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧
      ∀ᵐ x ∂m, a ≤ measureDensity μ m x ∧ measureDensity μ m x ≤ b) :
    ∃ j, recoveryDensityClass m j μ := by
  obtain ⟨a, b, ha, _, hb⟩ := h
  obtain ⟨j, hj⟩ := exists_nat_ge (max (1 / a) b)
  have hindex : max (1 / a) b ≤ (j : ℝ) + 2 := by linarith only [hj]
  have hl : 1 / ((j : ℝ) + 2) ≤ a := by
    have hrec := (div_le_iff₀ ha).mp ((le_max_left _ b).trans hindex)
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using hrec)
  have hu : b ≤ (j : ℝ) + 2 := (le_max_right _ _).trans hindex
  exact ⟨j, hac, hb.mono fun _ hx ↦ ⟨hl.trans hx.1, hx.2.trans hu⟩⟩

/-- Each density class belongs to the finite-energy domain. -/
theorem recoveryDensityClass_energy_lt_top [IsFiniteMeasure m]
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) {j : ℕ} {μ : HKMeasure X}
    (hμ : recoveryDensityClass m j μ) :
    relaxedEnergy E hE m μ (energyNegative_ne_top_of_finite_reference hE m μ) < ⊤ :=
  relaxedEnergy_lt_top_of_bounded_density m hE μ hμ.1 (hμ.2.mono fun _ hx ↦ hx.2)

/-- A set containing a sequence converging to each point is dense. -/
theorem dense_of_recovering_sequence {Y : Type*} [TopologicalSpace Y] {s : Set Y}
    (h : ∀ x : Y, ∃ y : ℕ → Y, (∀ n, y n ∈ s) ∧ Tendsto y atTop (𝓝 x)) : Dense s := by
  intro x
  obtain ⟨y, hy, hlim⟩ := h x
  exact mem_closure_of_tendsto hlim (Eventually.of_forall hy)

/-- On an empty base the unique finite measure belongs to every density class. -/
theorem recoveryDensityClass_of_isEmpty [IsEmpty X] [SigmaFinite m] (j : ℕ) (μ : HKMeasure X) :
    recoveryDensityClass m j μ := by
  refine ⟨?_, ae_of_all _ fun x ↦ isEmptyElim x⟩
  rw [Subsingleton.elim μ.toFiniteMeasure.toMeasure m]

/-- The unique HK measure on an empty base has descending metric slope zero. -/
theorem metricSlope_relaxedEnergy_eq_zero_of_isEmpty [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] [IsEmpty X] [IsFiniteMeasure m]
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (μ : HKMeasure X) :
    metricSlope (fun z ↦ relaxedEnergy E hE m z
      (energyNegative_ne_top_of_finite_reference hE m z)) μ = 0 := by
  have heq (ν : HKMeasure X) : ν = μ :=
    HKMeasure.equiv.injective (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))
  have hc : ({μ}ᶜ : Set (HKMeasure X)) = ∅ := by
    ext ν
    simp [heq ν]
  have hdom := recoveryDensityClass_energy_lt_top m hE (recoveryDensityClass_of_isEmpty m 0 μ)
  simp only [metricSlope, dom, mem_ofPred_eq, hdom, ite_true, hc, nhdsWithin_empty,
    limsup_bot, max_bot_right]

end EVIPaper.Sec5
