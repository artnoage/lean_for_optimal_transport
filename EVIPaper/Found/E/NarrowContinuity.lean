module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.E.Separation

/-! Author: codex. Convergence in cone-plan HK implies narrow convergence of finite measures. -/

@[expose] public section

namespace EVIPaper

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction

variable {X ι : Type*} [MeasurableSpace X]

/-- Vanishing cone distance forces convergence of total mass, including at the zero measure. -/
theorem tendsto_mass_of_hkDistance_tendsto_zero [Dist X] {l : Filter ι}
    {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).toFiniteMeasure.mass) l (𝓝 μ.toFiniteMeasure.mass) := by
  have hs : Tendsto (fun i ↦ Real.sqrt ((μs i).toFiniteMeasure.mass : ℝ)) l
      (𝓝 (Real.sqrt (μ.toFiniteMeasure.mass : ℝ))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ hd
    intro i
    rw [Real.dist_eq]
    exact abs_sqrt_mass_sub_le_hkDistance (μs i) μ
  apply NNReal.tendsto_coe.mp
  simpa only [Real.sq_sqrt (NNReal.coe_nonneg _)] using hs.pow 2

/-- At the zero measure the converse also holds. Both limits are equivalent to vanishing mass. -/
theorem hkDistance_zero_tendsto_zero_iff [Dist X] [TopologicalSpace X] [OpensMeasurableSpace X]
    {l : Filter ι} {μs : ι → HKMeasure X} :
    Tendsto (fun i ↦ hkDistance (μs i) ⟨0⟩) l (𝓝 0) ↔
      Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 0) := by
  constructor
  · intro hd
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
      (by simpa using tendsto_mass_of_hkDistance_tendsto_zero hd)
  · intro hn
    have hm : Tendsto (fun i ↦ (μs i).toFiniteMeasure.mass) l (𝓝 0) := by
      simpa [Function.comp_def] using (FiniteMeasure.continuous_mass.tendsto 0).comp hn
    simp_rw [hkDistance_zero_right]
    change Tendsto (fun i ↦ Real.sqrt ((μs i).toFiniteMeasure.mass : ℝ)) l (𝓝 0)
    simpa only [NNReal.coe_zero, Real.sqrt_zero] using (NNReal.tendsto_coe.mpr hm).sqrt

variable [MetricSpace X] [OpensMeasurableSpace X]

private theorem tendsto_unit_test_sq {l : Filter ι} {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0))
    {f : X → ℝ} {K : ℝ≥0} (hK : LipschitzWith K f) (hf : ∀ x, f x ∈ Icc 0 1) :
    Tendsto (fun i ↦ ∫ x, f x ^ 2 ∂((μs i).toFiniteMeasure : Measure X)) l
      (𝓝 (∫ x, f x ^ 2 ∂(μ.toFiniteMeasure : Measure X))) := by
  let T (ν : HKMeasure X) := (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂(ν.toFiniteMeasure : Measure X)).toReal
  have hs : Tendsto (fun i ↦ Real.sqrt (T (μs i))) l (𝓝 (Real.sqrt (T μ))) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun i ↦ (1 + Real.pi / 2 * (K : ℝ)) * hkDistance (μs i) μ)
      (fun _ ↦ dist_nonneg) (fun i ↦ ?_) ?_
    · rw [Real.dist_eq]
      exact abs_sqrt_test_sub_le_hkDistance (μs i) μ hK hf
    · simpa using hd.const_mul (1 + Real.pi / 2 * (K : ℝ))
  have hT (ν : HKMeasure X) : (∫ x, f x ^ 2 ∂(ν.toFiniteMeasure : Measure X)) = T ν :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun x ↦ sq_nonneg (f x)))
      (hK.continuous.pow 2).aestronglyMeasurable
  simp_rw [hT]
  simpa only [T, Real.sq_sqrt ENNReal.toReal_nonneg] using hs.pow 2

/-- Bounded real Lipschitz tests have convergent integrals whenever the cone distance vanishes. -/
theorem tendsto_lipschitz_integral_of_hkDistance_tendsto_zero {l : Filter ι}
    {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0)) (f : X →ᵇ ℝ)
    {K : ℝ≥0} (hK : LipschitzWith K f) :
    Tendsto (fun i ↦ ∫ x, f x ∂((μs i).toFiniteMeasure : Measure X)) l
      (𝓝 (∫ x, f x ∂(μ.toFiniteMeasure : Measure X))) := by
  -- A signed test is B times the difference of two squares with values in [0,1].
  let B := ‖f‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hbound (x : X) : -B ≤ f x ∧ f x ≤ B := by
    apply abs_le.mp
    exact (f.norm_coe_le_norm x).trans (by dsimp [B]; linarith)
  let u (x : X) := (B + f x) / (2 * B)
  let v (x : X) := (B - f x) / (2 * B)
  have hu (x : X) : u x ∈ Icc 0 1 := by
    obtain ⟨hl, hr⟩ := hbound x
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hv (x : X) : v x ∈ Icc 0 1 := by
    obtain ⟨hl, hr⟩ := hbound x
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  have hKu : LipschitzWith (‖(2 * B)⁻¹‖₊ * (0 + K)) u := by
    simpa only [u, div_eq_inv_mul, Function.comp_def, smul_eq_mul] using
      (lipschitzWith_smul ((2 * B)⁻¹)).comp ((LipschitzWith.const B).add hK)
  have hKv : LipschitzWith (‖(2 * B)⁻¹‖₊ * (0 + K)) v := by
    simpa only [v, div_eq_inv_mul, Function.comp_def, smul_eq_mul] using
      (lipschitzWith_smul ((2 * B)⁻¹)).comp ((LipschitzWith.const B).sub hK)
  have hint (m : Measure X) [IsFiniteMeasure m] {g : X → ℝ} (hc : Continuous g)
      (hg : ∀ x, g x ∈ Icc 0 1) : Integrable (fun x ↦ g x ^ 2) m := by
    apply (integrable_const (1 : ℝ)).mono' (hc.pow 2).aestronglyMeasurable
    exact ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change g x ^ 2 ≤ 1
      simpa only [one_pow] using pow_le_pow_left₀ (hg x).1 (hg x).2 2
  have repr (m : Measure X) [IsFiniteMeasure m] :
      (∫ x, f x ∂m) = B * ((∫ x, u x ^ 2 ∂m) - ∫ x, v x ^ 2 ∂m) := by
    rw [← integral_sub (hint m hKu.continuous hu) (hint m hKv.continuous hv), ← integral_const_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun x ↦ by dsimp [u, v]; field_simp; ring
  simp_rw [repr]
  exact ((tendsto_unit_test_sq hd hKu hu).sub (tendsto_unit_test_sq hd hKv hv)).const_mul B

private theorem tendsto_narrow_of_hkDistance_countablyGenerated {l : Filter ι}
    [l.IsCountablyGenerated] {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 μ.toFiniteMeasure) := by
  have hm := tendsto_mass_of_hkDistance_tendsto_zero hd
  by_cases hz : μ.toFiniteMeasure = 0
  · rw [hz]
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa [hz] using hm)
  cases isEmpty_or_nonempty X with
  | inl h =>
    let _ := h
    exact (hz (FiniteMeasure.toMeasure_injective (Subsingleton.elim _ _))).elim
  | inr h =>
    let _ := h
    apply (FiniteMeasure.tendsto_normalize_iff_tendsto hz).mp
    refine ⟨tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_, hm⟩
    rintro f hb ⟨K, hK⟩
    let g : X →ᵇ ℝ := { toFun := f, continuous_toFun := hK.continuous, map_bounded' := hb }
    have hI := tendsto_lipschitz_integral_of_hkDistance_tendsto_zero hd g hK
    have hm₀ := μ.toFiniteMeasure.mass_nonzero_iff.mpr hz
    have hr := NNReal.tendsto_coe.mpr hm
    have hr₀ : (μ.toFiniteMeasure.mass : ℝ) ≠ 0 := by exact_mod_cast hm₀
    have normalize (m : FiniteMeasure X) (hm' : m ≠ 0) :
        (∫ x, f x ∂(m.normalize : Measure X)) = (m.mass : ℝ)⁻¹ * ∫ x, f x ∂(m : Measure X) := by
      rw [m.toMeasure_normalize_eq_of_nonzero hm', integral_smul_nnreal_measure]
      simp only [NNReal.smul_def, NNReal.coe_inv, smul_eq_mul]
    rw [normalize _ hz]
    apply ((hr.inv₀ hr₀).mul hI).congr'
    filter_upwards [hm.eventually_ne hm₀] with i hi
    exact (normalize _ ((μs i).toFiniteMeasure.mass_nonzero_iff.mp hi)).symm

/-- Any net of finite measures whose cone distances to a limit tend to zero converges
narrowly. The base only needs to be metric with measurable open sets. -/
theorem tendsto_toFiniteMeasure_of_hkDistance_tendsto_zero {l : Filter ι}
    {μs : ι → HKMeasure X} {μ : HKMeasure X}
    (hd : Tendsto (fun i ↦ hkDistance (μs i) μ) l (𝓝 0)) :
    Tendsto (fun i ↦ (μs i).toFiniteMeasure) l (𝓝 μ.toFiniteMeasure) := by
  -- The pullback of the real neighborhood filter has a countable basis even for arbitrary l.
  let L := comap (fun ν : HKMeasure X ↦ hkDistance ν μ) (𝓝 0)
  have hn : Tendsto (fun ν : HKMeasure X ↦ ν.toFiniteMeasure) L (𝓝 μ.toFiniteMeasure) :=
    tendsto_narrow_of_hkDistance_countablyGenerated (μs := id) tendsto_comap
  exact hn.comp (tendsto_comap_iff.mpr hd)

end EVIPaper
