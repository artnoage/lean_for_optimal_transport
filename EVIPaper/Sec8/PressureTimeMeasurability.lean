module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.Defs.RelaxedEnergy
public import EVIPaper.Sec2.MeasureGeometry
public import EVIPaper.Sec8.PressureJacobian
public import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic

/-! Joint Radon–Nikodym densities for continuous SHK curves and strong measurability
of square-integrable spatial slices. Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open MeasureTheory ProbabilityTheory Set Metric Filter Topology TopologicalSpace EVIPaper EVIPaper.Sec2
open scoped ENNReal NNReal

/-! ### Markov kernels and jointly measurable densities from continuous SHK curves -/

section JointDensity

variable {T X : Type*}

/-- For a continuous curve `v : T → ProbabilityMeasure X` on a metric Borel space `X`,
evaluating on an open set `G ⊆ X` is lower semicontinuous. -/
theorem lowerSemicontinuous_measure_open_of_continuous
    [TopologicalSpace T] [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {v : T → ProbabilityMeasure X} (hv : Continuous v) {G : Set X} (hG : IsOpen G) :
    LowerSemicontinuous (fun t : T ↦ (v t : Measure X) G) := by
  intro t y hy
  have hlim : (v t : Measure X) G ≤ Filter.liminf (fun s ↦ (v s : Measure X) G) (𝓝 t) :=
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto (hv.tendsto t) hG
  exact Filter.eventually_lt_of_lt_liminf (hy.trans_le hlim)

/-- Any continuous curve `v : T → ProbabilityMeasure X` into the narrow topology on a metric
Borel space `X` is measurable into the Giry σ-algebra on `Measure X`. -/
theorem measurable_toMeasure_of_continuous
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {v : T → ProbabilityMeasure X} (hv : Continuous v) :
    Measurable (fun t : T ↦ (v t : Measure X)) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen
  intro G hG
  exact (lowerSemicontinuous_measure_open_of_continuous hv hG).measurable

/-- The Markov kernel associated with a continuous curve `u : T → SHKMeasure X`. -/
noncomputable def shkCurveKernel
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (u : T → SHKMeasure X) (hu : Continuous u) : Kernel T X where
  toFun t := (u t).toProbabilityMeasure.toMeasure
  measurable' := measurable_toMeasure_of_continuous
    (SHKMeasure.continuous_toProbabilityMeasure.comp hu)

instance shkCurveKernel_isMarkovKernel
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (u : T → SHKMeasure X) (hu : Continuous u) :
    IsMarkovKernel (shkCurveKernel u hu) :=
  ⟨fun t ↦ (u t).toProbabilityMeasure.prop⟩

/-- Jointly measurable real-valued Radon–Nikodym density of a continuous `SHKMeasure` curve `u`
with respect to a finite reference measure `ref`, built from `Kernel.rnDeriv`. -/
noncomputable def shkCurveJointDensity
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) (u : T → SHKMeasure X) (hu : Continuous u) (t : T) (x : X) : ℝ :=
  (Kernel.rnDeriv (shkCurveKernel u hu) (Kernel.const T ref) t x).toReal

theorem shkCurveJointDensity_measurable
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) (u : T → SHKMeasure X) (hu : Continuous u) :
    Measurable (Function.uncurry (shkCurveJointDensity ref u hu)) :=
  (Kernel.measurable_rnDeriv (shkCurveKernel u hu) (Kernel.const T ref)).ennreal_toReal

theorem shkCurveJointDensity_nonneg
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) (u : T → SHKMeasure X) (hu : Continuous u) (t : T) (x : X) :
    0 ≤ shkCurveJointDensity ref u hu t x :=
  ENNReal.toReal_nonneg

theorem shkCurveJointDensity_ae_eq
    [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [IsFiniteMeasure ref]
    (u : T → SHKMeasure X) (hu : Continuous u) (t : T) :
    ∀ᵐ x ∂ref, shkCurveJointDensity ref u hu t x = measureDensity (u t).toHKMeasure ref x := by
  have h := Kernel.rnDeriv_eq_rnDeriv_measure (κ := shkCurveKernel u hu) (η := Kernel.const T ref)
    (a := t)
  filter_upwards [h] with x hx
  exact congrArg ENNReal.toReal hx

/-- For any curve `u : ℝ → SHKMeasure X` continuous on `[0, ∞)`, there exists a jointly measurable
nonnegative density `ρ : ℝ → X → ℝ` agreeing with `measureDensity (u t).toHKMeasure ref` `ref`-a.e.
at every `t ≥ 0`. -/
theorem shkCurveOnIci_exists_jointDensity
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (ref : Measure X) [IsFiniteMeasure ref]
    {u : ℝ → SHKMeasure X} (hu : ContinuousOn u (Ici (0 : ℝ))) :
    ∃ ρ : ℝ → X → ℝ,
      Measurable (Function.uncurry ρ) ∧
      (∀ t x, 0 ≤ ρ t x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ᵐ x ∂ref, ρ t x = measureDensity (u t).toHKMeasure ref x) := by
  let uPos : ℝ → SHKMeasure X := fun t ↦ u (max t 0)
  have huPos : Continuous uPos :=
    hu.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  refine ⟨shkCurveJointDensity ref uPos huPos,
    shkCurveJointDensity_measurable ref uPos huPos,
    shkCurveJointDensity_nonneg ref uPos huPos, ?_⟩
  intro t ht
  have h := shkCurveJointDensity_ae_eq ref uPos huPos t
  simpa only [uPos, max_eq_left ht] using h

end JointDensity

/-! ### Strong measurability of `L²(ref)`-valued maps from joint measurability -/

section LpTimeMeasurability

/-- On a compact metric space with a finite Borel reference measure and second-countable target `V`,
`Lp V p ref` is separable for every `1 ≤ p < ∞`. -/
theorem separableSpace_Lp_compact_vec {X V : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SecondCountableTopology V] (ref : Measure X) [IsFiniteMeasure ref] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ (⊤ : ℝ≥0∞)) :
    SeparableSpace (Lp V p ref) :=
  (ContinuousMap.toLp_denseRange (α := X) (E := V) (p := p) ref ℝ hp).separableSpace
    (ContinuousMap.toLp (α := X) (E := V) p ref ℝ).continuous

/-- On a compact metric space with a finite Borel reference measure, `Lp ℝ p ref` is separable
for every `1 ≤ p < ∞`. -/
theorem separableSpace_Lp_compact {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] (ref : Measure X) [IsFiniteMeasure ref] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    SeparableSpace (Lp ℝ p ref) :=
  separableSpace_Lp_compact_vec ref hp

/-- In a second-countable Borel metric space, measurability of `t ↦ edist (F t) y` for all `y`
in a countable dense subset `D` suffices for Borel measurability of `F`. -/
theorem measurable_of_measurable_edist_dense {T E : Type*} [MeasurableSpace T]
    [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {D : Set E} (hD_cnt : D.Countable) (hD_dense : Dense D)
    {F : T → E} (hF : ∀ y ∈ D, Measurable (fun t : T ↦ edist (F t) y)) :
    Measurable F := by
  apply measurable_of_isOpen
  intro U hU
  let S : Set (E × ℚ) := {p | p.1 ∈ D ∧ (0 : ℝ) < (p.2 : ℝ) ∧ ball p.1 (p.2 : ℝ) ⊆ U}
  have hS_sub : S ⊆ D ×ˢ (univ : Set ℚ) := fun p hp ↦ ⟨hp.1, trivial⟩
  have hS_cnt : S.Countable := (hD_cnt.prod Set.countable_univ).mono hS_sub
  have hU_eq : U = ⋃ p ∈ S, ball p.1 (p.2 : ℝ) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
      obtain ⟨q, hq0, hqr⟩ := exists_rat_btwn (half_pos hr)
      obtain ⟨y, hy_ball, hyD⟩ := hD_dense.inter_open_nonempty (ball x (q : ℝ)) isOpen_ball
        ⟨x, mem_ball_self hq0⟩
      have hxy : dist x y < (q : ℝ) := by rwa [dist_comm]
      refine mem_biUnion (show (y, q) ∈ S from ⟨hyD, hq0, fun z hz ↦ hball ?_⟩) hxy
      calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
        _ < (q : ℝ) + (q : ℝ) := add_lt_add hz hy_ball
        _ < r := by linarith
    · exact iUnion₂_subset fun p hp ↦ hp.2.2
  rw [hU_eq, preimage_iUnion₂]
  refine MeasurableSet.biUnion hS_cnt fun p hp ↦ ?_
  have hpre : F ⁻¹' ball p.1 (p.2 : ℝ) =
      (fun t : T ↦ edist (F t) p.1) ⁻¹' Iio (ENNReal.ofReal (p.2 : ℝ)) := by
    ext t
    simp only [mem_preimage, mem_ball, mem_Iio, edist_dist,
      ENNReal.ofReal_lt_ofReal_iff hp.2.1]
  rw [hpre]
  exact hF p.1 hp.1 measurableSet_Iio

/-- In a second-countable Borel metric space, Borel measurability of a map `F : T → E` follows
from measurability of every distance function `t ↦ edist (F t) y`. -/
theorem measurable_of_measurable_edist {T E : Type*} [MeasurableSpace T]
    [MetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {F : T → E} (hF : ∀ y : E, Measurable (fun t : T ↦ edist (F t) y)) :
    Measurable F := by
  obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense E
  exact measurable_of_measurable_edist_dense hD_cnt hD_dense fun y _ ↦ hF y

/-- If `W : T → X → ℝ` is jointly measurable on `T × X` with `X` compact metric and `ref` finite
Borel, and each slice `W t` lies in `L²(ref)`, then `t ↦ (hW_mem t).toLp (W t)` is strongly
measurable as a map `T → Lp ℝ 2 ref`. -/
theorem stronglyMeasurable_toLp_of_joint_measurable {T X : Type*} [MeasurableSpace T]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (ref : Measure X) [IsFiniteMeasure ref]
    {W : T → X → ℝ} (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ t : T, MemLp (W t) 2 ref) :
    StronglyMeasurable (fun t : T ↦ (hW_mem t).toLp (W t)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let _ : SeparableSpace (Lp ℝ 2 ref) := separableSpace_Lp_compact ref (by norm_num)
  let _ : SecondCountableTopology (Lp ℝ 2 ref) := UniformSpace.secondCountable_of_separable _
  let _ : MeasurableSpace (Lp ℝ 2 ref) := borel (Lp ℝ 2 ref)
  let _ : BorelSpace (Lp ℝ 2 ref) := ⟨rfl⟩
  refine Measurable.stronglyMeasurable (measurable_of_measurable_edist fun y ↦ ?_)
  let y' : X → ℝ := (Lp.aestronglyMeasurable y).mk y
  have hy'_meas : Measurable y' := (Lp.aestronglyMeasurable y).stronglyMeasurable_mk.measurable
  have hy'_ae : (y : X → ℝ) =ᵐ[ref] y' := (Lp.aestronglyMeasurable y).ae_eq_mk
  have hedist_eq : ∀ t : T,
      edist ((hW_mem t).toLp (W t)) y =
        (∫⁻ x, ‖W t x - y' x‖ₑ ^ (2 : ℝ) ∂ref) ^ ((1 : ℝ) / 2) := by
    intro t
    have hdiff_ae : ((⇑((hW_mem t).toLp (W t)) - ⇑y : X → ℝ)) =ᵐ[ref] fun x ↦ W t x - y' x :=
      (hW_mem t).coeFn_toLp.sub hy'_ae
    have hdiff_meas : AEStronglyMeasurable (fun x ↦ W t x - y' x) ref :=
      ((hW_meas.comp measurable_prodMk_left).sub hy'_meas).aestronglyMeasurable
    rw [Lp.edist_def, eLpNorm_congr_ae hdiff_ae,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdiff_meas]
    simp
  simp_rw [hedist_eq]
  have hint_meas : Measurable (fun p : T × X ↦ ‖W p.1 p.2 - y' p.2‖ₑ ^ (2 : ℝ)) :=
    ((hW_meas.sub (hy'_meas.comp measurable_snd)).enorm).pow_const (2 : ℝ)
  exact (hint_meas.lintegral_prod_right').pow_const ((1 : ℝ) / 2)

/-- Any `Lp ℝ 2 ref`-valued map `P : T → Lp ℝ 2 ref` that agrees a.e. in space with a jointly
measurable `L²` family `W` for `μ`-a.e. `t` is `AEStronglyMeasurable` with respect to `μ`. -/
theorem aestronglyMeasurable_Lp_of_joint_measurable {T X : Type*} [MeasurableSpace T]
    {μ : Measure T} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (ref : Measure X) [IsFiniteMeasure ref]
    {W : T → X → ℝ} (hW_meas : Measurable (Function.uncurry W))
    (hW_mem : ∀ t : T, MemLp (W t) 2 ref)
    {P : T → Lp ℝ 2 ref} (hP : ∀ᵐ t ∂μ, (P t : X → ℝ) =ᵐ[ref] W t) :
    AEStronglyMeasurable P μ := by
  refine (stronglyMeasurable_toLp_of_joint_measurable ref hW_meas hW_mem).aestronglyMeasurable.congr ?_
  filter_upwards [hP] with t ht
  rw [Lp.ext_iff]
  exact (hW_mem t).coeFn_toLp.trans ht.symm

end LpTimeMeasurability

/-- The power pressure `L_E(c) = ∑ᵢ αᵢ (pᵢ - 1) c^{pᵢ}` is Borel measurable on `ℝ`. -/
theorem measurable_powerPressure {ι : Type*} [Fintype ι] (α p : ι → ℝ) :
    Measurable (powerPressure α p) := by
  unfold powerPressure powerE
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    measurable_const.mul (measurable_id.pow_const (p i))

/-- Nonnegativity of the power pressure on `[0, ∞)`. -/
theorem powerPressure_nonneg {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ powerPressure α p c :=
  powerE_nonneg (fun i ↦ mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le)) hc

/-- Monotonicity of the power pressure on `[0, ∞)`. -/
theorem powerPressure_mono {ι : Type*} [Fintype ι] {α p : ι → ℝ}
    (hα : ∀ i, 0 ≤ α i) (hp : ∀ i, 1 < p i) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (h : c₁ ≤ c₂) :
    powerPressure α p c₁ ≤ powerPressure α p c₂ := by
  unfold powerPressure powerE
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hc₁ h (zero_le_one.trans (hp i).le))
    (mul_nonneg (hα i) (sub_nonneg.mpr (hp i).le))

end EVIPaper.Sec8
