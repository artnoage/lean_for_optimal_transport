module

/- Part of the formalisation of Ambrosio, Gigli and Savaré, Gradient Flows in Metric Spaces
   and in the Space of Probability Measures (2nd ed., 2008). -/

public import GradientFlows.Ch7.Wasserstein
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# AGS Lemma 7.1.10: approximation by convolution in Wasserstein space

For `p ≥ 1`, any `μ ∈ P_p(E)` on a finite-dimensional real normed space `E`, and a nonnegative
integrable kernel `ρ` with `∫ ρ = 1` and finite `p`-moment `m_p^p(ρ) = ∫ ‖z‖^p ρ(z) dz`, the
rescaled mollifiers `ρ_ε(x) = ε^{-d} ρ(ε⁻¹ • x)` satisfy

  `W_p(μ, μ ∗ ρ_ε) ≤ ε · m_p(ρ)`   (7.1.15)

and `μ ∗ ρ_ε → μ` in `P_p(E)` as `ε ↓ 0`.

* `convProb`: additive convolution of probability measures.
* `wasserstein_conv_le`: general bound `W_p(μ, μ ∗ ν) ≤ (∫ ‖z‖^p dν)^{1/p}` on any separable
  normed space.
* `mollifier`, `mollifierMeasure`, `mollifierMeasure_eq_map_smul`,
  `convProb_mollifier_eq_withDensity`: rescaled mollifier probability measure and its convolution
  density `y ↦ ∫ ρ_ε(y - x) dμ(x)`.
* `wasserstein_conv_mollifier_le`, `dist_conv_mollifier_le`, `tendsto_conv_mollifier`:
  **AGS Lemma 7.1.10**.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal MeasureTheory

namespace GradientFlows

/-! ### General convolution bound in normed spaces -/

section GeneralConv

variable {E : Type*} [NormedAddCommGroup E] [SeparableSpace E]
  [MeasurableSpace E] [BorelSpace E]

/-- Additive convolution `μ ∗ ν` of two Borel probability measures. -/
noncomputable def convProb (μ ν : ProbabilityMeasure E) : ProbabilityMeasure E :=
  ⟨(μ : Measure E) ∗ (ν : Measure E),
    ⟨by rw [Measure.conv, Measure.map_apply measurable_add MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩⟩

@[simp]
theorem toMeasure_convProb (μ ν : ProbabilityMeasure E) :
    (convProb μ ν : Measure E) = (μ : Measure E) ∗ (ν : Measure E) := rfl

/-- General convolution Wasserstein bound: for any `0 < p` and Borel probability measures `μ, ν`
on a separable normed group `E`, `W_p(μ, μ ∗ ν) ≤ (∫ ‖z‖^p dν)^{1/p}`. -/
theorem wasserstein_conv_le {p : ℝ} (hp : 0 < p) (μ ν : ProbabilityMeasure E) :
    wasserstein p μ (convProb μ ν) ≤
      (∫⁻ z, edist z 0 ^ p ∂(ν : Measure E)) ^ (1 / p) := by
  let f : E × E → E × E := fun q ↦ (q.1, q.1 + q.2)
  have hf : Measurable f := measurable_fst.prodMk measurable_add
  let γ : ProbabilityMeasure (E × E) :=
    ⟨((μ : Measure E).prod (ν : Measure E)).map f,
      ⟨by rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hγ : γ ∈ transportPlans μ (convProb μ ν) := by
    constructor
    · change (Measure.map f ((μ : Measure E).prod (ν : Measure E))).map Prod.fst = (μ : Measure E)
      rw [Measure.map_map measurable_fst hf]
      exact Measure.fst_prod
    · change (Measure.map f ((μ : Measure E).prod (ν : Measure E))).map Prod.snd =
        (μ : Measure E) ∗ (ν : Measure E)
      rw [Measure.map_map measurable_snd hf]
      rfl
  refine (wasserstein_le_planCost hp hγ).trans_eq ?_
  congr 1
  change ∫⁻ w, distPowCost p w ∂(((μ : Measure E).prod (ν : Measure E)).map f) = _
  rw [lintegral_map (measurable_distPowCost p) hf]
  have heq : (fun q : E × E ↦ distPowCost p (f q)) = fun q ↦ edist q.2 0 ^ p := by
    funext q
    dsimp only [distPowCost, f]
    rw [edist_eq_enorm_sub, sub_add_cancel_left, enorm_neg, ← edist_zero_right]
  have hf2 : Measurable (fun q : E × E ↦ edist q.2 0 ^ p) :=
    (continuous_edist.comp (continuous_snd.prodMk continuous_const)).measurable.pow_const p
  rw [heq, lintegral_prod _ hf2.aemeasurable]
  simp only [lintegral_const, measure_univ, mul_one]

/-- Convolution preserves finite `p`-moments (`1 ≤ p`). -/
theorem hasFiniteMoment_conv {p : ℝ} (hp : 1 ≤ p) {μ ν : ProbabilityMeasure E}
    (hμ : HasFiniteMoment p (μ : Measure E)) (hν : HasFiniteMoment p (ν : Measure E)) :
    HasFiniteMoment p (convProb μ ν : Measure E) := by
  have hp0 : 0 ≤ p := by linarith
  refine ⟨0, ?_⟩
  simp only [ofReal_dist_rpow hp0]
  have hfn : Measurable (fun x : E ↦ edist x 0 ^ p) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  rw [toMeasure_convProb, Measure.conv, lintegral_map hfn measurable_add]
  have hle : ∫⁻ q, edist (q.1 + q.2) 0 ^ p ∂((μ : Measure E).prod (ν : Measure E)) ≤
      ∫⁻ q, 2 ^ (p - 1) * (edist q.1 0 ^ p + edist q.2 0 ^ p)
        ∂((μ : Measure E).prod (ν : Measure E)) := by
    refine lintegral_mono fun q ↦ ?_
    have htri : edist (q.1 + q.2) 0 ≤ edist q.1 0 + edist q.2 0 := by
      simpa only [edist_zero_right] using enorm_add_le q.1 q.2
    exact (ENNReal.rpow_le_rpow htri hp0).trans (ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp)
  refine lt_of_le_of_lt hle ?_
  have hf1 : Measurable (fun q : E × E ↦ edist q.1 0 ^ p) :=
    (continuous_edist.comp (continuous_fst.prodMk continuous_const)).measurable.pow_const p
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)),
    lintegral_add_left hf1]
  have h1 : ∫⁻ q, edist q.1 0 ^ p ∂((μ : Measure E).prod (ν : Measure E)) =
      ∫⁻ x, edist x 0 ^ p ∂(μ : Measure E) := by
    rw [lintegral_prod _ hf1.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have h2 : ∫⁻ q, edist q.2 0 ^ p ∂((μ : Measure E).prod (ν : Measure E)) =
      ∫⁻ y, edist y 0 ^ p ∂(ν : Measure E) := by
    have hf2 : Measurable (fun q : E × E ↦ edist q.2 0 ^ p) :=
      (continuous_edist.comp (continuous_snd.prodMk continuous_const)).measurable.pow_const p
    rw [lintegral_prod _ hf2.aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  rw [h1, h2]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by simp))
    (ENNReal.add_lt_top.2 ⟨lintegral_edist_rpow_lt_top hp hμ 0,
      lintegral_edist_rpow_lt_top hp hν 0⟩)

/-- Convolution lifted to `Wasserstein E p`. -/
noncomputable def convWasserstein {p : ℝ} [hp : Fact (1 ≤ p)]
    (μ ν : Wasserstein E p) : Wasserstein E p :=
  ⟨convProb μ.toProbabilityMeasure ν.toProbabilityMeasure,
    hasFiniteMoment_conv hp.out μ.hasFiniteMoment ν.hasFiniteMoment⟩

end GeneralConv

/-! ### Mollifiers and AGS Lemma 7.1.10 -/

section Mollifier

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]

/-- Rescaled mollifier `ρ_ε(x) = ε^{-d} ρ(ε⁻¹ • x)` (AGS `(7.1.14)`). -/
noncomputable def mollifier (ρ : E → ℝ) (ε : ℝ) (x : E) : ℝ :=
  ε⁻¹ ^ Module.finrank ℝ E * ρ (ε⁻¹ • x)

/-- The measure `ρ_ε · volume`. -/
noncomputable def mollifierMeasure (ρ : E → ℝ) (ε : ℝ) : Measure E :=
  (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (mollifier ρ ε x))

/-- Rescaling a density by `ε > 0` equals pushing the base density forward by `x ↦ ε • x`. -/
theorem mollifierMeasure_eq_map_smul {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    {ε : ℝ} (hε : 0 < ε) :
    mollifierMeasure ρ ε =
      ((volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (ρ x))).map (ε • ·) := by
  have hsmul_meas : Measurable (fun x : E ↦ ε • x) := measurable_const_smul ε
  have hinv_meas : Measurable (fun x : E ↦ ε⁻¹ • x) := measurable_const_smul ε⁻¹
  have hmol_meas : Measurable (fun x : E ↦ ENNReal.ofReal (mollifier ρ ε x)) :=
    (measurable_const.mul (hρ_meas.comp hinv_meas)).ennreal_ofReal
  ext s hs
  rw [mollifierMeasure, withDensity_apply _ hs, Measure.map_apply hsmul_meas hs,
    withDensity_apply _ (hsmul_meas hs)]
  have hmap := Measure.map_addHaar_smul (volume : Measure E) hε.ne'
  have habs : |(ε ^ Module.finrank ℝ E)⁻¹| = ε⁻¹ ^ Module.finrank ℝ E := by
    rw [abs_of_pos (inv_pos.2 (pow_pos hε _)), inv_pow]
  rw [habs] at hmap
  let g : E → ℝ≥0∞ := s.indicator (fun y ↦ ENNReal.ofReal (ρ (ε⁻¹ • y)))
  have hg_meas : Measurable g :=
    (hρ_meas.comp hinv_meas).ennreal_ofReal.indicator hs
  have hchange : ∫⁻ y, g y ∂((volume : Measure E).map (ε • ·)) =
      ∫⁻ x, g (ε • x) ∂(volume : Measure E) := lintegral_map hg_meas hsmul_meas
  rw [hmap, lintegral_smul_measure] at hchange
  have hlhs : ∫⁻ x, g (ε • x) ∂(volume : Measure E) =
      ∫⁻ x in (ε • ·) ⁻¹' s, ENNReal.ofReal (ρ x) ∂(volume : Measure E) := by
    rw [← lintegral_indicator (hsmul_meas hs)]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : ε • x ∈ s
    · simp only [g, Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ (ε • ·) ⁻¹' s from hx),
        inv_smul_smul₀ hε.ne']
    · simp only [g, Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show x ∉ (ε • ·) ⁻¹' s from hx)]
  have hrhs : ENNReal.ofReal (ε⁻¹ ^ Module.finrank ℝ E) * ∫⁻ y, g y ∂(volume : Measure E) =
      ∫⁻ y in s, ENNReal.ofReal (mollifier ρ ε y) ∂(volume : Measure E) := by
    rw [← lintegral_const_mul _ hg_meas, ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · simp only [g, Set.indicator_of_mem hy, mollifier]
      rw [← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.2 hε.le) _)]
    · simp only [g, Set.indicator_of_notMem hy, mul_zero]
  rw [← hlhs, ← hchange, smul_eq_mul, hrhs]

/-- If `∫⁻ ENNReal.ofReal (ρ x) dx = 1`, then `mollifierMeasure ρ ε` is a probability measure
for every `ε > 0`. -/
theorem isProbabilityMeasure_mollifierMeasure {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (mollifierMeasure ρ ε) := by
  rw [mollifierMeasure_eq_map_smul hρ_meas hε]
  have : IsProbabilityMeasure ((volume : Measure E).withDensity fun x ↦ ENNReal.ofReal (ρ x)) :=
    ⟨by rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hρ_one]⟩
  exact ⟨by rw [Measure.map_apply (measurable_const_smul ε) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- The rescaled mollifier packaged as a `ProbabilityMeasure E`. -/
noncomputable def mollifierProb {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1)
    {ε : ℝ} (hε : 0 < ε) : ProbabilityMeasure E :=
  ⟨mollifierMeasure ρ ε, isProbabilityMeasure_mollifierMeasure hρ_meas hρ_one hε⟩

/-- The convolved measure `μ ∗ ρ_ε` has density `y ↦ ∫ ρ_ε(y - x) dμ(x)` with respect to
`volume`. -/
theorem convProb_mollifier_eq_withDensity (μ : ProbabilityMeasure E)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    (convProb μ (mollifierProb hρ_meas hρ_one hε) : Measure E) =
      (volume : Measure E).withDensity
        (fun y ↦ ∫⁻ x, ENNReal.ofReal (mollifier ρ ε (y - x)) ∂(μ : Measure E)) := by
  have hmol_meas : Measurable (fun z : E ↦ ENNReal.ofReal (mollifier ρ ε z)) :=
    (measurable_const.mul (hρ_meas.comp (measurable_const_smul ε⁻¹))).ennreal_ofReal
  have : IsProbabilityMeasure (mollifierMeasure ρ ε) :=
    isProbabilityMeasure_mollifierMeasure hρ_meas hρ_one hε
  ext s hs
  rw [toMeasure_convProb, withDensity_apply _ hs]
  change ((μ : Measure E) ∗ mollifierMeasure ρ ε) s = _
  have h1_meas : Measurable (s.indicator (1 : E → ℝ≥0∞)) := measurable_const.indicator hs
  have hconv : ((μ : Measure E) ∗ mollifierMeasure ρ ε) s =
      ∫⁻ x, ∫⁻ z, s.indicator 1 (x + z) ∂(mollifierMeasure ρ ε) ∂(μ : Measure E) := by
    rw [← lintegral_indicator_one hs, Measure.lintegral_conv h1_meas]
  rw [hconv]
  have hinner : ∀ x : E,
      ∫⁻ z, s.indicator 1 (x + z) ∂(mollifierMeasure ρ ε) =
        ∫⁻ y in s, ENNReal.ofReal (mollifier ρ ε (y - x)) ∂(volume : Measure E) := by
    intro x
    have h1_shift : Measurable (fun z : E ↦ s.indicator (1 : E → ℝ≥0∞) (x + z)) :=
      h1_meas.comp (measurable_const_add x)
    rw [mollifierMeasure, lintegral_withDensity_eq_lintegral_mul _ hmol_meas h1_shift]
    have hshift := lintegral_add_left_eq_self (μ := (volume : Measure E))
      (fun y ↦ ENNReal.ofReal (mollifier ρ ε (y - x)) * s.indicator 1 y) x
    simp only [add_sub_cancel_left] at hshift
    simp only [Pi.mul_apply]
    rw [hshift, ← lintegral_indicator hs]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ s
    · simp [Set.indicator_of_mem hy]
    · simp [Set.indicator_of_notMem hy]
  simp_rw [hinner]
  have hpair_meas : Measurable (fun p : E × E ↦ ENNReal.ofReal (mollifier ρ ε (p.2 - p.1))) :=
    hmol_meas.comp (measurable_snd.sub measurable_fst)
  exact lintegral_lintegral_swap hpair_meas.aemeasurable

/-- `p`-moment scaling of the rescaled mollifier: `∫ ‖z‖^p ρ_ε(z) dz = ε^p ∫ ‖w‖^p ρ(w) dw`. -/
theorem lintegral_edist_rpow_mollifierMeasure {p : ℝ} (hp : 0 < p)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ z, edist z 0 ^ p ∂(mollifierMeasure ρ ε) =
      ENNReal.ofReal ε ^ p * ∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E) := by
  rw [mollifierMeasure_eq_map_smul hρ_meas hε]
  have hf_meas : Measurable (fun z : E ↦ edist z 0 ^ p) :=
    (continuous_edist.comp (continuous_id.prodMk continuous_const)).measurable.pow_const p
  have hfs_meas : Measurable (fun w : E ↦ edist (ε • w) 0 ^ p) :=
    hf_meas.comp (measurable_const_smul ε)
  have hprod_meas : Measurable (fun w : E ↦ edist w 0 ^ p * ENNReal.ofReal (ρ w)) :=
    hf_meas.mul hρ_meas.ennreal_ofReal
  rw [lintegral_map hf_meas (measurable_const_smul ε),
    lintegral_withDensity_eq_lintegral_mul _ hρ_meas.ennreal_ofReal hfs_meas,
    ← lintegral_const_mul _ hprod_meas]
  refine lintegral_congr fun w ↦ ?_
  change ENNReal.ofReal (ρ w) * edist (ε • w) 0 ^ p =
    ENNReal.ofReal ε ^ p * (edist w 0 ^ p * ENNReal.ofReal (ρ w))
  have hnorm : edist (ε • w) 0 = ENNReal.ofReal ε * edist w 0 := by
    rw [edist_zero_right, edist_zero_right, enorm_smul, Real.enorm_eq_ofReal hε.le]
  rw [hnorm, ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  ring

/-- Finite `p`-moment of `mollifierMeasure ρ ε` when `m_p^p(ρ) < ∞`. -/
theorem hasFiniteMoment_mollifierMeasure {p : ℝ} (hp : 0 < p)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hm : ∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    HasFiniteMoment p (mollifierMeasure ρ ε) := by
  refine ⟨0, ?_⟩
  simp only [ofReal_dist_rpow hp.le, lintegral_edist_rpow_mollifierMeasure hp hρ_meas hε]
  exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top) hm

/-- **AGS Lemma 7.1.10 (`(7.1.15)`)**: for `0 < p`, `μ ∈ P(E)`, and a mollifier `ρ` with
`∫ ρ = 1`, `W_p(μ, μ ∗ ρ_ε) ≤ ε · (∫ ‖w‖^p ρ(w) dw)^{1/p}`. -/
theorem wasserstein_conv_mollifier_le {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure E)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1)
    {ε : ℝ} (hε : 0 < ε) :
    wasserstein p μ (convProb μ (mollifierProb hρ_meas hρ_one hε)) ≤
      ENNReal.ofReal ε *
        (∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p) := by
  refine (wasserstein_conv_le hp μ (mollifierProb hρ_meas hρ_one hε)).trans_eq ?_
  change (∫⁻ z, edist z 0 ^ p ∂(mollifierMeasure ρ ε)) ^ (1 / p) = _
  rw [lintegral_edist_rpow_mollifierMeasure hp hρ_meas hε,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]

/-- Metric form of **AGS Lemma 7.1.10**: in `Wasserstein E p`, `dist μ (μ ∗ ρ_ε) ≤ ε · m_p(ρ)`. -/
theorem dist_conv_mollifier_le {p : ℝ} [hp : Fact (1 ≤ p)] (μ : Wasserstein E p)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1)
    (hm : ∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E) < ⊤)
    {ε : ℝ} (hε : 0 < ε) :
    dist μ (convWasserstein μ ⟨mollifierProb hρ_meas hρ_one hε,
      hasFiniteMoment_mollifierMeasure (by linarith [hp.out]) hρ_meas hm hε⟩) ≤
      ε * ((∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p)).toReal := by
  have hp0 : 0 < p := by linarith [hp.out]
  rw [Wasserstein.dist_eq]
  have hle := wasserstein_conv_mollifier_le hp0 μ.toProbabilityMeasure hρ_meas hρ_one hε
  have hne : ENNReal.ofReal ε *
      (∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) hm.ne)
  calc (wasserstein p μ.toProbabilityMeasure
          (convProb μ.toProbabilityMeasure (mollifierProb hρ_meas hρ_one hε))).toReal
      ≤ (ENNReal.ofReal ε *
          (∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p)).toReal :=
        ENNReal.toReal_mono hne hle
    _ = ε * ((∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p)).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε.le]

/-- Convergence of mollified measures in `P_p(E)` as `ε ↓ 0` (**AGS Lemma 7.1.10**). -/
theorem tendsto_conv_mollifier {p : ℝ} [hp : Fact (1 ≤ p)] (μ : Wasserstein E p)
    {ρ : E → ℝ} (hρ_meas : Measurable ρ)
    (hρ_one : ∫⁻ x, ENNReal.ofReal (ρ x) ∂(volume : Measure E) = 1)
    (hm : ∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E) < ⊤) :
    Tendsto (fun ε : ℝ ↦
        if hε : 0 < ε then
          convWasserstein μ ⟨mollifierProb hρ_meas hρ_one hε,
            hasFiniteMoment_mollifierMeasure (by linarith [hp.out]) hρ_meas hm hε⟩
        else μ)
      (𝓝[>] 0) (𝓝 μ) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set m := ((∫⁻ w, edist w 0 ^ p * ENNReal.ofReal (ρ w) ∂(volume : Measure E)) ^ (1 / p)).toReal
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  have hmem : Ioo (0 : ℝ) (δ / (m + 1)) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (div_pos hδ (by linarith))
  filter_upwards [hmem] with ε ⟨hε0, hε1⟩
  rw [dite_eq_left hε0, dist_comm]
  have h1 := dist_conv_mollifier_le μ hρ_meas hρ_one hm hε0
  have h2 : ε * m < δ := by
    calc ε * m ≤ ε * (m + 1) := by nlinarith
      _ < (δ / (m + 1)) * (m + 1) := mul_lt_mul_of_pos_right hε1 (by linarith)
      _ = δ := div_mul_cancel₀ δ (by linarith)
  exact lt_of_le_of_lt h1 h2

end Mollifier

end GradientFlows
