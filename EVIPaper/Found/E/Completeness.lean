module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.NarrowApproximation
public import EVIPaper.Found.M.FiniteProkhorov

/-! Completeness of the cone-plan HK metric. Author: codex.
The tightness proof follows antigravity's compact-tail argument (F1 §4.1). Each radius
has its own compact set. An intersection at shrinking radii gives a compact set in a
complete base, including when its closed bounded subsets need not be compact. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {X : Type*} [MeasurableSpace X] [MetricSpace X]

/-- A bounded Lipschitz cutoff controls mass outside a thickened set in terms of the
other endpoint's mass outside the original set. It also applies to the empty set. -/
theorem sqrt_measure_compl_cthickening_le [OpensMeasurableSpace X] (μ ν : HKMeasure X)
    (K : Set X) {r : ℝ} (hr : 0 < r) :
    Real.sqrt (μ.toFiniteMeasure (cthickening r K)ᶜ : ℝ) ≤
      Real.sqrt (ν.toFiniteMeasure Kᶜ : ℝ) + (1 + Real.pi / 2 * (r.toNNReal⁻¹ : ℝ≥0)) *
        hkDistance μ ν := by
  let cut := thickenedIndicator hr K
  let f (x : X) : ℝ := 1 - (cut x : ℝ)
  have hcut : LipschitzWith r.toNNReal⁻¹ (fun x ↦ (cut x : ℝ)) := by
    simpa only [one_mul, Function.comp_def, cut] using
      NNReal.isometry_coe.lipschitzWith.comp (lipschitzWith_thickenedIndicator hr K)
  have hLip : LipschitzWith r.toNNReal⁻¹ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hcut.dist_le_mul x y
    simpa only [f, Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm] using h
  have hf (x : X) : f x ∈ Icc 0 1 := by
    have hx : (cut x : ℝ) ≤ 1 := by exact_mod_cast thickenedIndicator_le_one hr K x
    exact ⟨sub_nonneg.mpr hx, sub_le_self _ (cut x).coe_nonneg⟩
  let I (η : HKMeasure X) := ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(η.toFiniteMeasure : Measure X)
  have hμ : (μ.toFiniteMeasure : Measure X) (cthickening r K)ᶜ ≤ I μ := by
    rw [← lintegral_indicator_one isClosed_cthickening.measurableSet.compl]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ (cthickening r K)ᶜ
    · have hout : x ∉ thickening r K := fun hx' ↦ hx (thickening_subset_cthickening r K hx')
      have hc : cut x = 0 := thickenedIndicator_zero hr K hout
      simp [indicator_of_mem hx, f, hc]
    · simp [indicator_of_notMem hx]
  have hν : I ν ≤ (ν.toFiniteMeasure : Measure X) Kᶜ := by
    apply le_trans _ (lintegral_indicator_one_le Kᶜ)
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ K
    · have hc : cut x = 1 := thickenedIndicator_one hr K hx
      simp [hx, f, hc]
    · simp only [mem_compl_iff, hx, not_false_eq_true, indicator_of_mem, Pi.one_apply]
      have hs : f x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (hf x).1 (hf x).2 2
      exact (ENNReal.ofReal_le_ofReal hs).trans_eq ENNReal.ofReal_one
  have hleft := Real.sqrt_le_sqrt (ENNReal.toReal_mono
    (lintegral_sq_unitTest_ne_top (μ.toFiniteMeasure : Measure X) hf) hμ)
  have hright := Real.sqrt_le_sqrt (ENNReal.toReal_mono (measure_ne_top _ _) hν)
  have htest := (le_abs_self _).trans (abs_sqrt_test_sub_le_hkDistance μ ν hLip hf)
  change Real.sqrt (I μ).toReal - Real.sqrt (I ν).toReal ≤ _ at htest
  change Real.sqrt ((μ.toFiniteMeasure : Measure X) (cthickening r K)ᶜ).toReal ≤
    Real.sqrt ((ν.toFiniteMeasure : Measure X) Kᶜ).toReal + _
  linarith

omit [MeasurableSpace X] in
/-- The intersection of shrinking closed thickenings of compact sets is compact on a
complete metric base. The individual thickenings may fail to be compact. -/
theorem isCompact_iInter_cthickening [CompleteSpace X] (K : ℕ → Set X)
    (hK : ∀ n, IsCompact (K n)) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    IsCompact (⋂ n, cthickening (r n) (K n)) := by
  apply TotallyBounded.isCompact_of_isClosed _ (isClosed_iInter fun _ ↦ isClosed_cthickening)
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := (hr.eventually_lt_const (half_pos hε)).exists
  obtain ⟨t, ht, hcover⟩ := Metric.totallyBounded_iff.mp (hK n).totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht, (iInter_subset _ n).trans ?_⟩
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (cthickening_subset_thickening' (half_pos hε) hn _ hx)
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.mp (hcover hy)
  exact mem_iUnion₂.mpr ⟨z, hz, Metric.mem_ball.mpr <|
    (dist_triangle x y z).trans_lt (by linarith [Metric.mem_ball.mp hyz])⟩

variable [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]

/-- At each positive scale, one thickened compact set captures all but a prescribed
mass of every member of an HK-Cauchy sequence. -/
theorem exists_compact_compl_cthickening_le_of_cauchySeq {u : ℕ → HKMeasure X} (hu : CauchySeq u)
    {r : ℝ} (hr : 0 < r) {v : ℝ≥0} (hv : 0 < v) :
    ∃ K : Set X, IsCompact K ∧ ∀ n, (u n).toFiniteMeasure (cthickening r K)ᶜ ≤ v := by
  let a := Real.sqrt (v : ℝ) / 2
  have ha : 0 < a := half_pos (Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hv))
  let C : ℝ := 1 + Real.pi / 2 * (r.toNNReal⁻¹ : ℝ≥0)
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (a / C) (div_pos ha hC)
  let F := (fun j ↦ (u j).toFiniteMeasure) '' Iic N
  have hF : F.Finite := (finite_Iic N).image _
  have ht := ((FiniteMeasureOps.isCompact_closure_iff_mass_bounded_and_tight F).mp
    hF.isCompact.closure).2
  obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp ht
    (ENNReal.ofReal (a ^ 2)) (ENNReal.ofReal_pos.mpr (sq_pos_of_pos ha))
  have hroot (j : ℕ) (hj : j ≤ N) : Real.sqrt ((u j).toFiniteMeasure Kᶜ : ℝ) ≤ a := by
    have h := htail ((u j).toFiniteMeasure : Measure X) ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    have h' := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (sq_nonneg a)] at h'
    exact (Real.sqrt_le_sqrt h').trans_eq (Real.sqrt_sq ha.le)
  refine ⟨K, hK, fun n ↦ ?_⟩
  have near : ∃ j ≤ N, hkDistance (u n) (u j) < a / C := by
    by_cases hn : n ≤ N
    · exact ⟨n, hn, (hkDistance_self _).trans_lt (div_pos ha hC)⟩
    · exact ⟨N, le_rfl, hN n (le_of_not_ge hn) N le_rfl⟩
  obtain ⟨j, hj, hd⟩ := near
  have hstep := sqrt_measure_compl_cthickening_le (u n) (u j) K hr
  have hmul : C * hkDistance (u n) (u j) < a := by
    simpa only [mul_comm] using (lt_div_iff₀ hC).mp hd
  have hbound : Real.sqrt ((u n).toFiniteMeasure (cthickening r K)ᶜ : ℝ) ≤ Real.sqrt (v : ℝ) := by
    calc
      _ ≤ Real.sqrt ((u j).toFiniteMeasure Kᶜ : ℝ) + C * hkDistance (u n) (u j) := hstep
      _ ≤ a + a := add_le_add (hroot j hj) hmul.le
      _ = _ := add_halves _
  exact_mod_cast (Real.sqrt_le_sqrt_iff (NNReal.coe_nonneg v)).mp hbound

/-- Every HK-Cauchy sequence of finite measures on a complete separable metric base
has uniformly small tails off compact sets. -/
theorem isTightMeasureSet_of_cauchySeq_hk {u : ℕ → HKMeasure X} (hu : CauchySeq u) :
    IsTightMeasureSet (FiniteMeasure.toMeasure '' range (fun n ↦ (u n).toFiniteMeasure)) := by
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  obtain ⟨v, hv, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' ℕ
  obtain ⟨r, -, hr, hlim⟩ :
      ∃ r : ℕ → ℝ, StrictAnti r ∧ (∀ n, 0 < r n) ∧ Tendsto r atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  choose K hK htail using fun j ↦ exists_compact_compl_cthickening_le_of_cauchySeq hu (hr j) (hv j)
  refine ⟨⋂ j, cthickening (r j) (K j), isCompact_iInter_cthickening K hK hlim, ?_⟩
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  rw [compl_iInter]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum fun j ↦ ?_).trans hsum.le)
  rw [← FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure]
  exact ENNReal.coe_le_coe.mpr (htail j n)

/-- The concrete cone-plan HK space is complete, including on the empty base. -/
noncomputable instance HKMeasure.instCompleteSpace : CompleteSpace (HKMeasure X) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  obtain ⟨R, _, hR⟩ := cauchySeq_bdd hu
  let b := R + dist (u 0) (⟨0⟩ : HKMeasure X)
  have hmass (n : ℕ) : (u n).toFiniteMeasure.mass ≤ (b ^ 2).toNNReal := by
    have hd : dist (u n) (⟨0⟩ : HKMeasure X) ≤ b :=
      (dist_triangle (u n) (u 0) ⟨0⟩).trans (add_le_add (hR n 0).le le_rfl)
    have hs : dist (u n) (⟨0⟩ : HKMeasure X) ^ 2 = ((u n).toFiniteMeasure.mass : ℝ) :=
      hkDistance_zero_right_sq (u n)
    apply NNReal.coe_le_coe.mp
    rw [Real.coe_toNNReal _ (sq_nonneg _), ← hs]
    exact pow_le_pow_left₀ dist_nonneg hd 2
  obtain ⟨μ, _, φ, hφ, hlim⟩ := FiniteMeasureOps.exists_tendsto_subseq_of_mass_le_of_tight
    (fun n ↦ (u n).toFiniteMeasure) _ hmass (isTightMeasureSet_of_cauchySeq_hk hu)
  refine ⟨⟨μ⟩, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_hkDistance_of_tendsto_toFiniteMeasure hlim)

end EVIPaper
