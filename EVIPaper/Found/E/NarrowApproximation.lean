module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.AtomicApproximation
public import EVIPaper.Found.E.Separation
public import EVIPaper.Found.M.ContinuityPartition

/-! Narrow convergence in the cone-plan HK distance. Author: codex.
Fix a finite continuity partition near the limiting measure. Moving each cell to its
center and discarding the remainder works throughout one narrow neighborhood. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set TopologicalSpace
open scoped NNReal ENNReal Topology

variable {X ι J : Type*} [MeasurableSpace X]

/-- Convergence of weights on finitely many fixed atoms implies convergence in HK. -/
theorem tendsto_hkDistance_weightedAtoms [PseudoMetricSpace X] (s : Finset ι) (xs : ι → X)
    {l : Filter J} {w : J → ι → ℝ≥0} {a : ι → ℝ≥0}
    (hw : ∀ j ∈ s, Tendsto (fun i ↦ w i j) l (𝓝 (a j))) :
    Tendsto (fun i ↦ hkDistance ⟨weightedAtoms s xs (w i)⟩ ⟨weightedAtoms s xs a⟩) l (𝓝 0) := by
  have hsum : Tendsto (fun i ↦ ∑ j ∈ s, |(w i j : ℝ) - (a j : ℝ)|) l (𝓝 0) := by
    simpa only [sub_self, abs_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum s fun j hj ↦ ((NNReal.tendsto_coe.mpr (hw j hj)).sub_const (a j : ℝ)).abs)
  have hsq := squeeze_zero (fun i ↦ sq_nonneg _) (fun i ↦ hkDistance_weightedAtoms_sq_le s xs (w i) a)
    hsum
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (hkDistance_nonneg _ _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Around each finite measure, one finite set of centers works throughout a narrow
neighborhood. The weights are continuous at the prescribed measure, even when its mass is zero. -/
theorem exists_narrow_weightedAtoms_approximation [PseudoMetricSpace X] [OpensMeasurableSpace X]
    (μ : FiniteMeasure X) {xs : ℕ → X} (hdense : DenseRange xs) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (w : FiniteMeasure X → ℕ → ℝ≥0),
      (∀ i, ContinuousAt (fun ν ↦ w ν i) μ) ∧
      ∀ᶠ ν in 𝓝 μ, hkDistance ⟨ν⟩ ⟨weightedAtoms (Finset.range N) xs (w ν)⟩ < ε := by
  let b := ε ^ 2 / 2
  have hb : 0 < b := div_pos (sq_pos_of_pos hε) (by norm_num)
  have hmpos : 0 < (μ.mass : ℝ) + 1 := by positivity
  let r := Real.sqrt (b / ((μ.mass : ℝ) + 1))
  have hfrac := div_pos hb hmpos
  have hr : 0 < r := Real.sqrt_pos.mpr hfrac
  have hrad : r ^ 2 * (μ.mass : ℝ) < b := by
    rw [show r ^ 2 = b / ((μ.mass : ℝ) + 1) from Real.sq_sqrt hfrac.le]
    calc
      _ < b / ((μ.mass : ℝ) + 1) * ((μ.mass : ℝ) + 1) :=
        (mul_lt_mul_of_pos_left (lt_add_one _) hfrac)
      _ = b := div_mul_cancel₀ _ hmpos.ne'
  obtain ⟨A, hm, hsmall, hfront, hcover, hdisj⟩ :=
    FiniteMeasureOps.exists_small_continuity_partition (μ : Measure X) hdense hr
  obtain ⟨N, hN⟩ := FiniteMeasureOps.finite_prefix_small_remainder (μ : Measure X)
    hm hcover hdisj (ENNReal.ofReal_pos.mpr hb)
  let s := Finset.range N
  let U := ⋃ j ∈ s, A j
  have htail : (μ Uᶜ : ℝ) < b := by
    have h : (μ : Measure X) Uᶜ < ENNReal.ofReal b := by
      simpa only [U, s, Finset.mem_range] using hN
    simpa only [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.coe_toReal,
      ENNReal.toReal_ofReal hb.le] using
        (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr h
  have hlim {B : Set X} (hB : (μ : Measure X) (frontier B) = 0) :
      ContinuousAt (fun ν : FiniteMeasure X ↦ ν B) μ := by
    apply FiniteMeasureOps.tendsto_apply_of_null_frontier tendsto_id
    exact (FiniteMeasure.null_iff_toMeasure_null _ _).mpr hB
  have hU : (μ : Measure X) (frontier Uᶜ) = 0 := by
    rw [frontier_compl]
    apply measure_mono_null (s.finite_toSet.frontier_biUnion_subset A)
    exact (measure_biUnion_null_iff s.finite_toSet.countable).mpr (fun j _ ↦ hfront j)
  have hB : Tendsto (fun ν : FiniteMeasure X ↦ r ^ 2 * (ν.mass : ℝ) + (ν Uᶜ : ℝ))
      (𝓝 μ) (𝓝 (r ^ 2 * (μ.mass : ℝ) + (μ Uᶜ : ℝ))) :=
    ((NNReal.tendsto_coe.mpr (FiniteMeasure.continuous_mass.tendsto μ)).const_mul _).add
      (NNReal.tendsto_coe.mpr (hlim hU))
  refine ⟨N, fun ν i ↦ ν (A i), fun j ↦ hlim (hfront j), ?_⟩
  have hlt : r ^ 2 * (μ.mass : ℝ) + (μ Uᶜ : ℝ) < ε ^ 2 := by
    dsimp [b] at hrad htail
    linarith
  filter_upwards [hB.eventually_lt_const hlt] with ν hν
  have he := hkDistance_weightedAtoms_sq_le_of_cells ν s xs A hm
    (fun _ _ _ _ hij ↦ hdisj hij) hr.le (fun j _ ↦ (hsmall j).trans Metric.ball_subset_closedBall)
  exact (abs_lt_of_sq_lt_sq' (he.trans_lt hν) hε.le).2

variable [MetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- Narrow convergence of finite measures implies HK convergence at every mass.
The filter is arbitrary. On the empty base every finite measure is zero. -/
theorem tendsto_hkDistance_of_tendsto_toFiniteMeasure {l : Filter J}
    {μs : J → FiniteMeasure X} {μ : FiniteMeasure X} (h : Tendsto μs l (𝓝 μ)) :
    Tendsto (fun i ↦ hkDistance ⟨μs i⟩ ⟨μ⟩) l (𝓝 0) := by
  cases isEmpty_or_nonempty X with
  | inl hempty =>
    have eqμ (i : J) : μs i = μ := FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _)
    simp only [eqμ, hkDistance_self]
    exact tendsto_const_nhds
  | inr hnonempty =>
    obtain ⟨xs, hdense⟩ := exists_dense_seq X
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have he : 0 < ε / 3 := by positivity
    obtain ⟨N, w, hw, ha⟩ := exists_narrow_weightedAtoms_approximation μ hdense he
    let Q (ν : FiniteMeasure X) : HKMeasure X := ⟨weightedAtoms (Finset.range N) xs (w ν)⟩
    have hμ : hkDistance ⟨μ⟩ (Q μ) < ε / 3 := ha.self_of_nhds
    have hm := tendsto_hkDistance_weightedAtoms (Finset.range N) xs
      (w := fun i ↦ w (μs i)) (a := w μ) (fun j _ ↦ (hw j).tendsto.comp h)
    filter_upwards [h.eventually ha, hm.eventually_lt_const he] with i hi hj
    change hkDistance ⟨μs i⟩ (Q (μs i)) < ε / 3 at hi
    change hkDistance (Q (μs i)) (Q μ) < ε / 3 at hj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hkDistance_nonneg _ _)]
    have h₁ := hkDistance_triangle ⟨μs i⟩ (Q (μs i)) (Q μ)
    have h₂ := hkDistance_triangle ⟨μs i⟩ (Q μ) ⟨μ⟩
    rw [hkDistance_comm (Q μ) ⟨μ⟩] at h₂
    linarith

/-- Fixed centers and finitely many variable weights form a dense family of finite measures. -/
theorem dense_weightedAtoms_range (xs : ℕ → X) (hdense : DenseRange xs) :
    Dense (⋃ N : ℕ, range (fun w : ℕ → ℝ≥0 ↦
      (⟨weightedAtoms (Finset.range N) xs w⟩ : HKMeasure X))) := by
  apply Metric.dense_iff.mpr
  intro μ ε hε
  obtain ⟨N, w, _, ha⟩ := exists_narrow_weightedAtoms_approximation μ.toFiniteMeasure hdense hε
  refine ⟨_, ?_, mem_iUnion.mpr ⟨N, mem_range_self (w μ.toFiniteMeasure)⟩⟩
  exact Metric.mem_ball.mpr ((hkDistance_comm _ _).trans_lt ha.self_of_nhds)

end EVIPaper
