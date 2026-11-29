module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.M.FinitePlans
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! codex. Prokhorov compactness for finite measures in their narrow topology.
Adding one fixed atom makes probability normalization continuous even at the zero measure. -/

@[expose] public section

namespace EVIPaper.FiniteMeasureOps

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X]

section Forward

variable [TopologicalSpace X] [T2Space X] [BorelSpace X]

/-- Bounded masses and uniform compact tails give compact narrow closure for finite measures. -/
theorem isCompact_closure_of_mass_le_of_tight {S : Set (FiniteMeasure X)} (C : ℝ≥0)
    (hm : ∀ μ ∈ S, μ.mass ≤ C) (ht : IsTightMeasureSet (FiniteMeasure.toMeasure '' S)) :
    IsCompact (closure S) := by
  obtain ⟨u, -, hpos, hlim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have tails (n : ℕ) : ∃ K : Set X, IsCompact K ∧ ∀ μ ∈ S, μ Kᶜ ≤ u n := by
    obtain ⟨K, hK, h⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (u n) (ENNReal.coe_pos.mpr (hpos n))
    refine ⟨K, hK, fun μ hμ ↦ ENNReal.coe_le_coe.mp ?_⟩
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using h _ ⟨μ, hμ, rfl⟩
  choose K hK htail using tails
  apply (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le C hlim
    (isCompact_accumulate hK) (Or.inr monotone_accumulate)).closure_of_subset
  exact fun μ hμ ↦ ⟨hm μ hμ, fun n ↦
    (μ.apply_mono (compl_subset_compl.mpr subset_accumulate)).trans (htail n μ hμ)⟩

end Forward

section Normalization

private theorem mass_add_atom (o : X) (μ : FiniteMeasure X) :
    (μ + pointMass o).mass = μ.mass + 1 := by
  change (μ + pointMass o) univ = μ univ + 1
  rw [FiniteMeasure.coeFn_add, Pi.add_apply]
  simp [pointMass]

variable [TopologicalSpace X] [OpensMeasurableSpace X] [Nonempty X]

private noncomputable def normalizeWithAtom (o : X) (μ : FiniteMeasure X) : ProbabilityMeasure X :=
  (μ + pointMass o).normalize

private theorem continuous_normalizeWithAtom (o : X) :
    Continuous (normalizeWithAtom o : FiniteMeasure X → ProbabilityMeasure X) := by
  apply continuous_iff_continuousAt.mpr
  intro μ
  apply FiniteMeasure.tendsto_normalize_of_tendsto (tendsto_id.add tendsto_const_nhds)
  exact (FiniteMeasure.mass_nonzero_iff _).mp (by rw [mass_add_atom]; positivity)

/-- Narrow convergence is detected by total mass and the probability obtained after adding
one fixed atom. The fixed atom keeps the normalization defined continuously at zero mass. -/
private theorem isInducing_mass_normalizeWithAtom (o : X) :
    IsInducing (fun μ : FiniteMeasure X ↦ (μ.mass, normalizeWithAtom o μ)) := by
  let f := fun μ : FiniteMeasure X ↦ (μ.mass, normalizeWithAtom o μ)
  have hf : Continuous f := FiniteMeasure.continuous_mass.prodMk (continuous_normalizeWithAtom o)
  apply isInducing_iff_nhds.mpr
  intro μ
  refine le_antisymm (hf.tendsto μ).le_comap ?_
  let L := comap f (𝓝 (f μ))
  have hpair : Tendsto f L (𝓝 (f μ)) := tendsto_comap
  have hm : Tendsto FiniteMeasure.mass L (𝓝 μ.mass) := (continuous_fst.tendsto (f μ)).comp hpair
  have hp : Tendsto (normalizeWithAtom o) L (𝓝 (normalizeWithAtom o μ)) :=
    (continuous_snd.tendsto (f μ)).comp hpair
  have hsum : Tendsto (fun ν : FiniteMeasure X ↦ ν + pointMass o) L (𝓝 (μ + pointMass o)) := by
    apply FiniteMeasure.tendsto_of_tendsto_normalize_testAgainstNN_of_tendsto_mass hp
    simpa only [mass_add_atom] using hm.add_const 1
  change Tendsto id L (𝓝 μ)
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro g
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hsum g
  simp only [FiniteMeasure.toMeasure_add, integral_add_measure (g.integrable _) (g.integrable _)] at h
  exact (tendsto_add_const_iff _).mp h

end Normalization

/-- Metrizability of the existing narrow topology, including the empty base. -/
theorem metrizableSpace_finiteMeasure [MetricSpace X] [SecondCountableTopology X] [BorelSpace X] :
    MetrizableSpace (FiniteMeasure X) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    have : Subsingleton (FiniteMeasure X) :=
      ⟨fun μ ν ↦ FiniteMeasure.toMeasure_injective (Subsingleton.elim μ.toMeasure ν.toMeasure)⟩
    have h : IsInducing (fun _ : FiniteMeasure X ↦ ()) := ⟨Subsingleton.elim _ _⟩
    exact h.isEmbedding.metrizableSpace
  | inr hX => exact (isInducing_mass_normalizeWithAtom hX.some).isEmbedding.metrizableSpace

section Polish

variable [MetricSpace X] [SecondCountableTopology X] [BorelSpace X]

/-- A sequence with bounded masses and uniformly small tails off compact sets has
a narrowly convergent subsequence. The limiting measure may have zero mass. -/
theorem exists_tendsto_subseq_of_mass_le_of_tight (μ : ℕ → FiniteMeasure X) (C : ℝ≥0)
    (hm : ∀ n, (μ n).mass ≤ C)
    (ht : IsTightMeasureSet (FiniteMeasure.toMeasure '' range μ)) :
    ∃ ν ∈ closure (range μ), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  have := metrizableSpace_finiteMeasure (X := X)
  have hmass : ∀ ν ∈ range μ, ν.mass ≤ C := by
    rintro _ ⟨n, rfl⟩
    exact hm n
  have hc := isCompact_closure_of_mass_le_of_tight C hmass ht
  exact hc.isSeqCompact (fun n ↦ subset_closure (mem_range_self n))

omit [SecondCountableTopology X] in
/-- On a proper metric base it suffices to control tails outside closed balls about one point. -/
theorem isCompact_closure_of_closedBall_tails [ProperSpace X] {S : Set (FiniteMeasure X)}
    (C : ℝ≥0) (hm : ∀ μ ∈ S, μ.mass ≤ C) (o : X)
    (ht : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, ∀ μ ∈ S, μ.toMeasure (Metric.closedBall o r)ᶜ ≤ ε) :
    IsCompact (closure S) := by
  apply isCompact_closure_of_mass_le_of_tight C hm
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨r, hr⟩ := ht ε hε
  exact ⟨Metric.closedBall o r, isCompact_closedBall o r, fun _ ⟨μ, hμ, he⟩ ↦ he ▸ hr μ hμ⟩

/-- On a complete separable metric base compact narrow closure is equivalent to bounded
mass and uniform tightness of the underlying finite measures. -/
theorem isCompact_closure_iff_mass_bounded_and_tight [CompleteSpace X] (S : Set (FiniteMeasure X)) :
    IsCompact (closure S) ↔
      (∃ C : ℝ≥0, ∀ μ ∈ S, μ.mass ≤ C) ∧ IsTightMeasureSet (FiniteMeasure.toMeasure '' S) := by
  refine ⟨fun hc ↦ ?_, fun ⟨⟨C, hm⟩, ht⟩ ↦ isCompact_closure_of_mass_le_of_tight C hm ht⟩
  obtain ⟨C, hC⟩ := hc.bddAbove_image FiniteMeasure.continuous_mass.continuousOn
  have hm (μ : FiniteMeasure X) (hμ : μ ∈ S) : μ.mass ≤ C :=
    hC ⟨μ, subset_closure hμ, rfl⟩
  refine ⟨⟨C, hm⟩, ?_⟩
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  cases isEmpty_or_nonempty X with
  | inl hX => exact ⟨univ, isCompact_univ, by simp⟩
  | inr hX =>
    let o := hX.some
    let P := normalizeWithAtom o '' closure S
    have hP : IsCompact P := hc.image (continuous_normalizeWithAtom o)
    have ht := MeasureTheory.isTightMeasureSet_of_isCompact_closure (S := P)
      (by rwa [hP.isClosed.closure_eq])
    let b : ℝ≥0∞ := (↑(C + 1) : ℝ≥0∞)
    have hb : b ≠ 0 := by dsimp [b]; positivity
    have hf : b ≠ ⊤ := ENNReal.coe_ne_top
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (ε / b) (ENNReal.div_pos hε.ne' hf)
    refine ⟨K, hK, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    let ρ := μ + pointMass o
    have hp : normalizeWithAtom o μ ∈ P := ⟨μ, subset_closure hμ, rfl⟩
    have hmass : (ρ.mass : ℝ≥0∞) ≤ b := by
      apply ENNReal.coe_le_coe.mpr
      exact (mass_add_atom o μ).le.trans (add_le_add (hm μ hμ) (le_refl 1))
    calc
      μ.toMeasure Kᶜ ≤ ρ.toMeasure Kᶜ := by simp [ρ, Measure.add_apply]
      _ = (ρ.mass : ℝ≥0∞) * (normalizeWithAtom o μ : Measure X) Kᶜ := by
        rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,
          ← ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ← ENNReal.coe_mul]
        exact congrArg (fun a : ℝ≥0 ↦ (a : ℝ≥0∞)) (ρ.self_eq_mass_mul_normalize Kᶜ)
      _ ≤ b * (ε / b) := mul_le_mul' hmass (htail _ ⟨_, hp, rfl⟩)
      _ = ε := ENNReal.mul_div_cancel hb hf

/-- A closed set supports a relatively compact family of all its Dirac masses precisely when
the set itself is compact. In particular every noncompact closed ball defeats a ball-tail test. -/
theorem isCompact_closure_diracs_iff [CompleteSpace X] {A : Set X} (hA : IsClosed A) :
    IsCompact (closure (pointMass '' A)) ↔ IsCompact A := by
  constructor
  · intro hc
    have ht := ((isCompact_closure_iff_mass_bounded_and_tight _).mp hc).2
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
      (1 / 2) (by norm_num)
    apply hK.of_isClosed_subset hA
    intro x hx
    by_contra hn
    have h := htail _ ⟨pointMass x, ⟨x, hx, rfl⟩, rfl⟩
    norm_num [pointMass, Measure.dirac_apply' _ hK.measurableSet.compl, hn] at h
  · intro h
    exact (h.image continuous_pointMass).closure

end Polish

end EVIPaper.FiniteMeasureOps
