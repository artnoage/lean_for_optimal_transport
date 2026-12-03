module

public import GradientFlows.Ch5.WeakHilbert
public import GradientFlows.Ch5.Tightness
public import GradientFlows.Ch5.ClosedSetLimits
public import GradientFlows.Ch5.DistributionalConvergence
import Mathlib.Tactic

/-!
# Weak tightness and narrow convergence in Hilbert spaces

Formalisation of Lemma 5.1.12 (pp. 114–115, equations `(5.1.31)`–`(5.1.36)`) of
Ambrosio, Gigli and Savaré, *Gradient Flows in Metric Spaces and in the Space of Probability
Measures*, second edition (2008). Written by antigravity. Extended-real (5.1.33b) by codex.

## Main definitions

* `IsWeaklyTight K`: the weak tightness condition `(5.1.32)` for a family `K : Set (Measure X)`
  on a Hilbert space `X`: for every `ε > 0`, there is `R` with `μ (closedBall 0 R)ᶜ ≤ ε` for
  all `μ ∈ K`.
* `WeakNormData.toWeakNormProb` / `WeakNormData.ofWeakNormProb`: the canonical Borel bijection
  identifying `ProbabilityMeasure X` with `ProbabilityMeasure (WeakNormSpace d)`.

## Main results (Lemma 5.1.12)

* `(a)` `WeakNormData.isCompact_of_isCompact_weakSpace` (in `WeakHilbert.lean`): every weakly
  compact subset of `X` is compact in `WeakNormSpace d`.
* `(b)` `WeakNormData.isCompact_sublevel_weakNorm` and
  `WeakNormData.lowerSemicontinuous_weakNorm_of_coercive`: a weakly l.s.c. function
  `g : X → EReal` with `g(x) → +∞` as `‖x‖ → ∞` `(5.1.31)` is l.s.c. on `WeakNormSpace d` with
  compact sublevels.
* `(c)` `WeakNormData.isTightMeasureSet_of_isWeaklyTight` and
  `WeakNormData.isCompact_closure_of_isWeaklyTight`: a weakly tight family `(5.1.32)` is tight
  and relatively compact in `ProbabilityMeasure (WeakNormSpace d)`.
* `(d)` `WeakNormData.erealIntegral_le_liminf_of_isWeaklyTight` (`(5.1.33a)`) and
  `WeakNormData.tendsto_integral_of_isWeaklyTight` /
  `WeakNormData.tendsto_erealIntegral_of_isWeaklyTight` (`(5.1.33b)`): limit theorems for Borel
  integrands that are weakly l.s.c. / weakly continuous on bounded sets with uniformly integrable
  negative part / modulus.
* `(e)` `isWeaklyTight_iff_exists_lintegral_le` (`(5.1.34)`): characterization of weak tightness
  by a Borel coercive function `h : X → [0, +∞]` with uniformly bounded integrals.
* `(f)` `WeakNormData.tendsto_weakNormProb_iff_forall_cylindrical` (`(5.1.35)`): under weak
  tightness, narrow convergence in `P(X_ϖ)` is equivalent to convergence against all cylindrical
  functions `φ ∈ Cyl(X)`.
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

section WeakTightnessDef

variable {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]

/-- **Weak tightness condition (5.1.32)** for a family `K` of measures on a normed space `X`:
for every `ε > 0`, there is a closed ball `closedBall 0 R` whose complement has `μ`-measure
at most `ε` for all `μ ∈ K`. -/
def IsWeaklyTight (K : Set (Measure X)) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ R : ℝ, ∀ μ ∈ K, μ (Metric.closedBall (0 : X) R)ᶜ ≤ ε

theorem IsWeaklyTight.mono {K K' : Set (Measure X)} (h : IsWeaklyTight K) (hsub : K' ⊆ K) :
    IsWeaklyTight K' := fun ε hε => by
  obtain ⟨R, hR⟩ := h ε hε
  exact ⟨R, fun μ hμ => hR μ (hsub hμ)⟩

/-- **Lemma 5.1.12(e), (5.1.34)**: a family `K` of measures is weakly tight iff there exists a
Borel function `h : X → [0, +∞]` tending to `+∞` as `‖x‖ → ∞` with uniformly bounded integrals
over `K`. -/
theorem isWeaklyTight_iff_exists_lintegral_le [OpensMeasurableSpace X] {K : Set (Measure X)} :
    IsWeaklyTight K ↔
      ∃ (h : X → ℝ≥0∞), Measurable h ∧
        Tendsto h (Filter.comap norm atTop) (𝓝 ∞) ∧
        ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ μ ∈ K, ∫⁻ x, h x ∂μ ≤ C := by
  constructor
  · intro hWT
    -- Choose an increasing sequence of radii `R_k ≥ k` with `μ (closedBall 0 R_k)ᶜ ≤ 2⁻¹^(k+1)`.
    have hrad : ∀ k : ℕ, ∃ R : ℝ, (k : ℝ) ≤ R ∧
        ∀ μ ∈ K, μ (Metric.closedBall (0 : X) R)ᶜ ≤ (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := by
      intro k
      have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (k + 1) :=
        ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
      obtain ⟨R₀, hR₀⟩ := hWT _ hpos
      refine ⟨max R₀ k, le_max_right _ _, fun μ hμ => ?_⟩
      refine (measure_mono ?_).trans (hR₀ μ hμ)
      exact Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (le_max_left _ _))
    choose R hRk hRμ using hrad
    let h : X → ℝ≥0∞ := fun x => ∑' k : ℕ, (Metric.closedBall (0 : X) (R k))ᶜ.indicator 1 x
    refine ⟨h, ?_, ?_, 1, ENNReal.one_lt_top, ?_⟩
    · refine Measurable.tsum (fun k => ?_)
      exact measurable_const.indicator Metric.isClosed_closedBall.isOpen_compl.measurableSet
    · -- Coercivity: `h(x) → ∞` as `‖x‖ → ∞`.
      rw [ENNReal.tendsto_nhds_top_iff_nat]
      intro N
      let B : ℝ := (Finset.range (N + 1)).sum (fun k => max (R k) 0)
      rw [Filter.eventually_comap]
      refine Filter.eventually_atTop.mpr ⟨B + 1, fun r hr x hrx => ?_⟩
      have hgt : ∀ k ∈ Finset.range (N + 1), R k < ‖x‖ := by
        intro k hk
        have hle : max (R k) 0 ≤ B :=
          Finset.single_le_sum (f := fun j => max (R j) 0) (fun _ _ => le_max_right _ _) hk
        have hRk_le : R k ≤ max (R k) 0 := le_max_left _ _
        linarith
      have hsum_eq : ∑ k ∈ Finset.range (N + 1),
          (Metric.closedBall (0 : X) (R k))ᶜ.indicator (1 : X → ℝ≥0∞) x = ((N + 1 : ℕ) : ℝ≥0∞) := by
        have h1 : ∀ k ∈ Finset.range (N + 1),
            (Metric.closedBall (0 : X) (R k))ᶜ.indicator (1 : X → ℝ≥0∞) x = 1 := by
          intro k hk
          rw [Set.indicator_of_mem]
          · rfl
          · simp [Metric.mem_closedBall, dist_zero_right, not_le.mpr (hgt k hk)]
        rw [Finset.sum_congr rfl h1]
        simp
      have hge : ((N + 1 : ℕ) : ℝ≥0∞) ≤ h x := by
        rw [← hsum_eq]
        exact ENNReal.sum_le_tsum (Finset.range (N + 1))
      exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self N) hge
    · intro μ hμ
      change ∫⁻ x, ∑' k : ℕ, (Metric.closedBall (0 : X) (R k))ᶜ.indicator 1 x ∂μ ≤ 1
      rw [lintegral_tsum (f := fun k x => (Metric.closedBall (0 : X) (R k))ᶜ.indicator 1 x)
        (fun k => (measurable_const.indicator Metric.isClosed_closedBall.isOpen_compl.measurableSet).aemeasurable)]
      calc ∑' k : ℕ, ∫⁻ x, (Metric.closedBall (0 : X) (R k))ᶜ.indicator 1 x ∂μ
          = ∑' k : ℕ, μ (Metric.closedBall (0 : X) (R k))ᶜ := by
            refine tsum_congr (fun k => ?_)
            rw [lintegral_indicator Metric.isClosed_closedBall.isOpen_compl.measurableSet]
            simp
        _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (k + 1) := ENNReal.tsum_le_tsum (fun k => hRμ k μ hμ)
        _ = 1 := by
            simp_rw [pow_succ, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
            have h12 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
              have h2 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
                rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
              exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) h2.symm
            rw [h12, inv_inv, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
  · rintro ⟨h, hm, hcoerc, C, hCtop, hC⟩ ε hε
    rcases eq_or_ne C 0 with rfl | hC0
    · -- `∫⁻ h dμ = 0` for all `μ ∈ K`: pick `R` so `h x ≥ 1` for `‖x‖ > R`.
      rw [ENNReal.tendsto_nhds_top_iff_nnreal] at hcoerc
      have hev := hcoerc 1
      rw [Filter.eventually_comap] at hev
      obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
      refine ⟨R, fun μ hμ => ?_⟩
      have h0 : ∫⁻ x, h x ∂μ = 0 := le_antisymm (hC μ hμ) bot_le
      have hle : μ (Metric.closedBall (0 : X) R)ᶜ ≤ ∫⁻ x, h x ∂μ := by
        calc μ (Metric.closedBall (0 : X) R)ᶜ
            = ∫⁻ _ in (Metric.closedBall (0 : X) R)ᶜ, (1 : ℝ≥0∞) ∂μ := by simp
          _ ≤ ∫⁻ x in (Metric.closedBall (0 : X) R)ᶜ, h x ∂μ := by
              refine setLIntegral_mono' Metric.isClosed_closedBall.isOpen_compl.measurableSet
                (fun x hx => ?_)
              have hgt : R < ‖x‖ := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hx
              exact (hR ‖x‖ hgt.le x rfl).le
          _ ≤ ∫⁻ x, h x ∂μ := setLIntegral_le_lintegral _ _
      rw [h0] at hle
      exact hle.trans bot_le
    · -- `0 < C < ∞`: pick `M : ℝ≥0` with `C / M ≤ ε` (e.g., `M > (C / ε).toReal`).
      rcases eq_or_ne ε ∞ with rfl | hεtop
      · exact ⟨0, fun _ _ => le_top⟩
      · let M : ℝ≥0 := ((C / ε).toReal + 1).toNNReal
        have hM_pos : (0 : ℝ≥0∞) < (M : ℝ≥0∞) := by
          have hpos : (0 : ℝ) < (C / ε).toReal + 1 := by positivity
          exact ENNReal.coe_pos.mpr (Real.toNNReal_pos.mpr hpos)
        have hM_ge : C / ε ≤ (M : ℝ≥0∞) := by
          have hfin : C / ε ≠ ∞ := ENNReal.div_ne_top hCtop.ne hε.ne'
          rw [← ENNReal.ofReal_toReal hfin]
          change ENNReal.ofReal (C / ε).toReal ≤ ENNReal.ofReal ((C / ε).toReal + 1)
          exact ENNReal.ofReal_le_ofReal (by linarith)
        rw [ENNReal.tendsto_nhds_top_iff_nnreal] at hcoerc
        have hev := hcoerc M
        rw [Filter.eventually_comap] at hev
        obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
        refine ⟨R, fun μ hμ => ?_⟩
        have hcheb : (M : ℝ≥0∞) * μ (Metric.closedBall (0 : X) R)ᶜ ≤ C := by
          calc (M : ℝ≥0∞) * μ (Metric.closedBall (0 : X) R)ᶜ
              = ∫⁻ _ in (Metric.closedBall (0 : X) R)ᶜ, (M : ℝ≥0∞) ∂μ := by simp
            _ ≤ ∫⁻ x in (Metric.closedBall (0 : X) R)ᶜ, h x ∂μ := by
                refine setLIntegral_mono' Metric.isClosed_closedBall.isOpen_compl.measurableSet
                  (fun x hx => ?_)
                have hgt : R < ‖x‖ := by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hx
                exact (hR ‖x‖ hgt.le x rfl).le
            _ ≤ ∫⁻ x, h x ∂μ := setLIntegral_le_lintegral _ _
            _ ≤ C := hC μ hμ
        have hdiv : μ (Metric.closedBall (0 : X) R)ᶜ ≤ C / (M : ℝ≥0∞) :=
          ENNReal.le_div_iff_mul_le (Or.inl hM_pos.ne') (Or.inl ENNReal.coe_ne_top) |>.mpr
            (by rwa [mul_comm])
        have hCM : C / (M : ℝ≥0∞) ≤ ε := by
          rw [ENNReal.div_le_iff_le_mul (Or.inl hM_pos.ne') (Or.inl ENNReal.coe_ne_top)]
          have := (ENNReal.div_le_iff_le_mul (Or.inl hε.ne') (Or.inl hεtop)).mp hM_ge
          rwa [mul_comm] at this
        exact hdiv.trans hCM

end WeakTightnessDef

/-! ### Lemma 5.1.12(b)–(f) on a separable real Hilbert space -/

section Lemma5112

variable {ι : Type*} {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

namespace WeakNormData

variable (d : WeakNormData ι X)

/-! #### Part (b): Coercive weakly l.s.c. functions -/

/-- **Lemma 5.1.12(b), sublevel compactness**: if `g : X → EReal` is weakly l.s.c. and
coercive (`g(x) → +∞` as `‖x‖ → ∞`, `(5.1.31)`), then every sublevel `{w | g w.val ≤ c}` for
`c < ⊤` is compact in `WeakNormSpace d`. -/
theorem isCompact_sublevel_weakNorm {g : X → EReal}
    (hg_lsc : LowerSemicontinuous (fun z : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm z)))
    (hg_coerc : Tendsto g (Filter.comap norm atTop) (𝓝 ⊤))
    {c : EReal} (hc : c < ⊤) :
    IsCompact {w : WeakNormSpace d | g w.val ≤ c} := by
  have hev := hg_coerc.eventually (Ioi_mem_nhds hc)
  rw [Filter.eventually_comap] at hev
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp hev
  let S : Set X := {x : X | g x ≤ c}
  have hS_sub : S ⊆ Metric.closedBall (0 : X) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have hgt : c < g x := hR ‖x‖ hlt.le x rfl
    exact not_lt_of_ge hx hgt
  have hS_weak_closed : IsClosed (toWeakSpace ℝ X '' S) := by
    have heq : toWeakSpace ℝ X '' S =
        {z : WeakSpace ℝ X | g ((toWeakSpace ℝ X).symm z) ≤ c} := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · intro hz
        exact ⟨(toWeakSpace ℝ X).symm z, hz, by simp⟩
    rw [heq]
    exact hg_lsc.isClosed_preimage c
  have hS_weak_compact : IsCompact (toWeakSpace ℝ X '' S) :=
    (isCompact_closedBall_weakSpace (0 : X) R).of_isClosed_subset hS_weak_closed
      (Set.image_mono hS_sub)
  have hS_img : d.toWeakNormCLM '' S = {w : WeakNormSpace d | g w.val ≤ c} := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hw
      exact ⟨w.val, hw, by ext; rfl⟩
  rw [← hS_img]
  exact d.isCompact_of_isCompact_weakSpace hS_weak_compact

/-- **Lemma 5.1.12(b), lower semicontinuity**: under `(5.1.31)`, `g` is lower semicontinuous on
`WeakNormSpace d`. -/
theorem lowerSemicontinuous_weakNorm_of_coercive {g : X → EReal}
    (hg_lsc : LowerSemicontinuous (fun z : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm z)))
    (hg_coerc : Tendsto g (Filter.comap norm atTop) (𝓝 ⊤)) :
    LowerSemicontinuous (fun w : WeakNormSpace d => g w.val) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  rcases eq_or_lt_of_le (le_top : c ≤ ⊤) with rfl | hc
  · simp [isClosed_univ]
  · exact (d.isCompact_sublevel_weakNorm hg_lsc hg_coerc hc).isClosed

/-! #### Pushing probability measures between `X` and `WeakNormSpace d` -/

section ProbMeasures

variable [SeparableSpace X]
variable [MeasurableSpace X] [BorelSpace X]
variable [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

/-- View a Borel probability measure `μ ∈ P(X)` as a Borel probability measure in `P(X_ϖ)`
via the canonical Borel isomorphism `d.toWeakNormCLM`. -/
noncomputable def toWeakNormProb (μ : ProbabilityMeasure X) :
    ProbabilityMeasure (WeakNormSpace d) :=
  μ.map d.toWeakNormCLM

/-- Pull back a Borel probability measure `ν ∈ P(X_ϖ)` to `P(X)` via `d.measurableEquiv.symm`. -/
noncomputable def ofWeakNormProb (ν : ProbabilityMeasure (WeakNormSpace d)) :
    ProbabilityMeasure X :=
  ν.map d.measurableEquiv.symm

omit [SeparableSpace X] in
theorem toWeakNormProb_apply (μ : ProbabilityMeasure X) {s : Set (WeakNormSpace d)}
    (hs : MeasurableSet s) :
    (d.toWeakNormProb μ : Measure (WeakNormSpace d)) s = (μ : Measure X) (d.toWeakNormCLM ⁻¹' s) := by
  rw [toWeakNormProb, ProbabilityMeasure.toMeasure_map μ]
  exact Measure.map_apply d.toWeakNormCLM.continuous.measurable hs

theorem ofWeakNormProb_toWeakNormProb (μ : ProbabilityMeasure X) :
    d.ofWeakNormProb (d.toWeakNormProb μ) = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ofWeakNormProb, toWeakNormProb,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map d.measurableEquiv.symm.measurable d.toWeakNormCLM.continuous.measurable]
  have hid : (d.measurableEquiv.symm : WeakNormSpace d → X) ∘ d.toWeakNormCLM = id := by
    ext x
    exact d.measurableEquiv.symm_apply_apply x
  rw [hid, Measure.map_id]

theorem toWeakNormProb_ofWeakNormProb (ν : ProbabilityMeasure (WeakNormSpace d)) :
    d.toWeakNormProb (d.ofWeakNormProb ν) = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toWeakNormProb, ofWeakNormProb,
    ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map d.toWeakNormCLM.continuous.measurable d.measurableEquiv.symm.measurable]
  have hid : (d.toWeakNormCLM : X → WeakNormSpace d) ∘ d.measurableEquiv.symm = id := by
    funext w
    exact d.measurableEquiv.apply_symm_apply w
  rw [hid, Measure.map_id]

theorem toWeakNormProb_injective : Function.Injective d.toWeakNormProb :=
  Function.LeftInverse.injective d.ofWeakNormProb_toWeakNormProb

theorem lintegral_toWeakNormProb (μ : ProbabilityMeasure X) {f : X → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ w, f w.val ∂(d.toWeakNormProb μ : Measure (WeakNormSpace d)) =
      ∫⁻ x, f x ∂(μ : Measure X) := by
  have hmeas : Measurable (fun w : WeakNormSpace d => f w.val) := by
    have heq : (fun w : WeakNormSpace d => f w.val) = f ∘ d.measurableEquiv.symm := by
      ext w
      congr 1
      have h1 := d.measurableEquiv.apply_symm_apply w
      exact (congrArg WeakNormSpace.val h1).symm
    rw [heq]
    exact hf.comp d.measurableEquiv.symm.measurable
  rw [toWeakNormProb, ProbabilityMeasure.toMeasure_map μ,
    lintegral_map hmeas d.toWeakNormCLM.continuous.measurable]
  rfl

theorem integral_toWeakNormProb (μ : ProbabilityMeasure X) {f : X → ℝ} (hf : Measurable f) :
    ∫ w, f w.val ∂(d.toWeakNormProb μ : Measure (WeakNormSpace d)) =
      ∫ x, f x ∂(μ : Measure X) := by
  have hmeas : Measurable (fun w : WeakNormSpace d => f w.val) := by
    have heq : (fun w : WeakNormSpace d => f w.val) = f ∘ d.measurableEquiv.symm := by
      ext w
      congr 1
      have h1 := d.measurableEquiv.apply_symm_apply w
      exact (congrArg WeakNormSpace.val h1).symm
    rw [heq]
    exact hf.comp d.measurableEquiv.symm.measurable
  rw [toWeakNormProb, ProbabilityMeasure.toMeasure_map μ,
    integral_map d.toWeakNormCLM.continuous.aemeasurable hmeas.aestronglyMeasurable]
  rfl

theorem erealIntegral_toWeakNormProb (μ : ProbabilityMeasure X) {g : X → EReal}
    (hg : Measurable g) :
    erealIntegral (d.toWeakNormProb μ : Measure (WeakNormSpace d)) (fun w => g w.val) =
      erealIntegral (μ : Measure X) g := by
  rw [erealIntegral, erealIntegral,
    d.lintegral_toWeakNormProb μ (f := fun x => (g x).toENNReal)
      (EReal.continuous_toENNReal.measurable.comp hg),
    d.lintegral_toWeakNormProb μ (f := fun x => (-g x).toENNReal)
      ((EReal.continuous_toENNReal.comp continuous_neg).measurable.comp hg)]

/-! #### Part (c): Weak tightness implies tightness and relative compactness in `P(X_ϖ)` -/

omit [SeparableSpace X] in
/-- **Lemma 5.1.12(c), tightness**: a weakly tight family `K ⊆ P(X)` pushes forward to a tight
family of measures on `WeakNormSpace d`. -/
theorem isTightMeasureSet_of_isWeaklyTight {K : Set (ProbabilityMeasure X)}
    (hWT : IsWeaklyTight ((fun μ : ProbabilityMeasure X => (μ : Measure X)) '' K)) :
    IsTightMeasureSet ((fun μ : ProbabilityMeasure X =>
      (d.toWeakNormProb μ : Measure (WeakNormSpace d))) '' K) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨R, hR⟩ := hWT ε hε
  refine ⟨d.toWeakNormCLM '' Metric.closedBall (0 : X) R,
    d.isCompact_closedBall_weakNorm 0 R, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hcomp_meas : MeasurableSet (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)ᶜ :=
    (d.isClosed_closedBall_weakNorm 0 R).isOpen_compl.measurableSet
  rw [d.toWeakNormProb_apply μ hcomp_meas]
  have hpre : d.toWeakNormCLM ⁻¹' (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)ᶜ =
      (Metric.closedBall (0 : X) R)ᶜ := by
    rw [Set.preimage_compl, Set.preimage_image_eq _ d.toWeakNormCLM_injective]
  rw [hpre]
  exact hR μ ⟨μ, hμ, rfl⟩

omit [SeparableSpace X] in
/-- **Lemma 5.1.12(c), relative compactness**: a weakly tight family `K ⊆ P(X)` has compact
closure in `ProbabilityMeasure (WeakNormSpace d)`. -/
theorem isCompact_closure_of_isWeaklyTight {K : Set (ProbabilityMeasure X)}
    (hWT : IsWeaklyTight ((fun μ : ProbabilityMeasure X => (μ : Measure X)) '' K)) :
    IsCompact (closure (d.toWeakNormProb '' K)) := by
  refine isCompact_closure_of_isTight ?_
  have heq : {x : Measure (WeakNormSpace d) | ∃ μ ∈ d.toWeakNormProb '' K, (μ : Measure (WeakNormSpace d)) = x} =
      (fun μ : ProbabilityMeasure X => (d.toWeakNormProb μ : Measure (WeakNormSpace d))) '' K := by
    ext ν
    simp [Set.mem_image]
  rw [heq]
  exact d.isTightMeasureSet_of_isWeaklyTight hWT

/-- Every weak-norm probability is tight. Its pullback to the strong Hilbert space is a
probability on a Polish space, and the map to the weak-norm space is continuous. — codex -/
theorem isTightMeasureSet_singleton_weakNormProb (ν : ProbabilityMeasure (WeakNormSpace d)) :
    IsTightMeasureSet {ν.toMeasure} := by
  let μ := d.ofWeakNormProb ν
  have ht := (isTightMeasureSet_singleton (μ := μ.toMeasure)).map d.toWeakNormCLM.continuous
  rw [Set.image_singleton] at ht
  have he : (d.toWeakNormProb μ).toMeasure = μ.toMeasure.map d.toWeakNormCLM :=
    ProbabilityMeasure.toMeasure_map _
  rwa [← he, d.toWeakNormProb_ofWeakNormProb] at ht

/-- Narrow convergence in the weak-norm space guarantees uniform tightness there, without
uniform control by strong norm balls. — codex -/
theorem isTightMeasureSet_range_of_tendsto_weakNormProb
    {μ : ProbabilityMeasure (WeakNormSpace d)} {μs : ℕ → ProbabilityMeasure (WeakNormSpace d)}
    (hμ : Tendsto μs atTop (𝓝 μ)) : IsTightMeasureSet (Set.range fun n => (μs n).toMeasure) :=
  isTightMeasureSet_range_of_tendsto hμ (d.isTightMeasureSet_singleton_weakNormProb μ)
    (fun n => d.isTightMeasureSet_singleton_weakNormProb (μs n))

/-- The plan compactness assertion of AGS Theorem 5.4.4(i), pp. 127–128. For a convergent
first marginal in the weak-norm topology, a uniform positive moment of the second marginal
suffices for compactness of the joint family in that topology. — codex -/
theorem isCompact_closure_range_plans_of_tendsto_fst_of_moment
    {γ : ℕ → ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)}
    {μ : ProbabilityMeasure (WeakNormSpace d)} {νs : ℕ → ProbabilityMeasure X}
    (hfst : Tendsto (fun n => (γ n).map Prod.fst) atTop (𝓝 μ))
    (hsnd : ∀ n, (γ n).map Prod.snd = d.toWeakNormProb (νs n))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(νs n).toMeasure) ≤ C) :
    IsCompact (closure (Set.range γ)) := by
  have hwt : IsWeaklyTight ((fun ν : ProbabilityMeasure X => ν.toMeasure) '' Set.range νs) := by
    refine isWeaklyTight_iff_exists_lintegral_le.mpr
      ⟨fun x : X => ENNReal.ofReal (‖x‖ ^ p), ?_, ?_, C, ENNReal.coe_lt_top, ?_⟩
    · exact ENNReal.measurable_ofReal.comp (continuous_norm.rpow_const (fun _ => Or.inr hp.le)).measurable
    · exact (ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_atTop hp)).comp tendsto_comap
    · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact hM n
  have ht₁ := d.isTightMeasureSet_range_of_tendsto_weakNormProb hfst
  have ht₂ := d.isTightMeasureSet_of_isWeaklyTight hwt
  apply isCompact_closure_of_isTightMeasureSet
  apply IsTightMeasureSet.prodMk
  · apply ht₁.subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  · apply ht₂.subset
    rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
    exact ⟨νs n, ⟨n, rfl⟩, (congrArg ProbabilityMeasure.toMeasure (hsnd n)).symm⟩

/-- The plans in Theorem 5.4.4(i) admit a narrowly converging subsequence whose limit has
precisely the prescribed limiting first marginal. — codex -/
theorem exists_tendsto_subseq_plans_of_tendsto_fst_of_moment
    {γ : ℕ → ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d)}
    {μ : ProbabilityMeasure (WeakNormSpace d)} {νs : ℕ → ProbabilityMeasure X}
    (hfst : Tendsto (fun n => (γ n).map Prod.fst) atTop (𝓝 μ))
    (hsnd : ∀ n, (γ n).map Prod.snd = d.toWeakNormProb (νs n))
    {p : ℝ} (hp : 0 < p) {C : ℝ≥0}
    (hM : ∀ n, (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂(νs n).toMeasure) ≤ C) :
    ∃ γ' : ProbabilityMeasure (WeakNormSpace d × WeakNormSpace d), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (γ ∘ φ) atTop (𝓝 γ') ∧ γ'.map Prod.fst = μ := by
  have hc := d.isCompact_closure_range_plans_of_tendsto_fst_of_moment hfst hsnd hp hM
  obtain ⟨γ', _, φ, hφ, hγ⟩ := hc.tendsto_subseq (fun n => subset_closure (Set.mem_range_self n))
  refine ⟨γ', φ, hφ, hγ, tendsto_nhds_unique ?_ (hfst.comp hφ.tendsto_atTop)⟩
  exact (ProbabilityMeasure.continuous_map (continuous_fst (X := WeakNormSpace d)
    (Y := WeakNormSpace d))).continuousAt.tendsto.comp hγ

/-! #### Part (d): Limit theorems for weakly (semi)continuous integrands on bounded sets -/

/-- Push-forward along `d.toWeakNormCLM` preserves uniform integrability `(5.1.18)`. -/
private theorem unifIntegrableWRT_toWeakNormProb {μs : ℕ → ProbabilityMeasure X}
    {h : X → ℝ≥0∞} (hm : Measurable h)
    (hUI : UnifIntegrableWRT h (Set.range fun n => (μs n : Measure X))) :
    UnifIntegrableWRT (fun w : WeakNormSpace d => h w.val)
      (Set.range fun n => (d.toWeakNormProb (μs n) : Measure (WeakNormSpace d))) := by
  intro ε hε
  obtain ⟨k, hk⟩ := hUI ε hε
  refine ⟨k, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hmeas_set : MeasurableSet {x : X | (k : ℝ≥0∞) ≤ h x} := measurableSet_le measurable_const hm
  have hmeas_ind : Measurable ({x : X | (k : ℝ≥0∞) ≤ h x}.indicator h) := hm.indicator hmeas_set
  have hset_w : MeasurableSet {w : WeakNormSpace d | (k : ℝ≥0∞) ≤ h w.val} := by
    have hmw : Measurable (fun w : WeakNormSpace d => h w.val) := by
      have heq : (fun w : WeakNormSpace d => h w.val) = h ∘ d.measurableEquiv.symm := by
        ext w; congr 1
        exact (congrArg WeakNormSpace.val (d.measurableEquiv.apply_symm_apply w)).symm
      rw [heq]
      exact hm.comp d.measurableEquiv.symm.measurable
    exact measurableSet_le measurable_const hmw
  rw [← lintegral_indicator hset_w]
  have hind_eq : (fun w : WeakNormSpace d =>
      {w : WeakNormSpace d | (k : ℝ≥0∞) ≤ h w.val}.indicator (fun w => h w.val) w) =
      fun w => ({x : X | (k : ℝ≥0∞) ≤ h x}.indicator h) w.val := by
    ext w
    by_cases hw : (k : ℝ≥0∞) ≤ h w.val <;> simp [hw]
  rw [hind_eq, d.lintegral_toWeakNormProb (μs n) hmeas_ind, lintegral_indicator hmeas_set]
  exact hk _ ⟨n, rfl⟩

/-- **Lemma 5.1.12(d), (5.1.33a)**: if `μ_n → μ` narrowly in `P(X_ϖ)` and `{μ_n}` is weakly
tight, then for every Borel `g : X → EReal` with `g⁻` uniformly integrable w.r.t. `{μ_n}` that
is weakly l.s.c. on every bounded subset of `X`, `∫ g dμ ≤ liminf_n ∫ g dμ_n`. -/
theorem erealIntegral_le_liminf_of_isWeaklyTight
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X)))
    {g : X → EReal} (hgm : Measurable g)
    (hUI : UnifIntegrableWRT (fun x => (-g x).toENNReal) (Set.range fun n => (μs n : Measure X)))
    (hg_wlsc : ∀ R : ℝ, LowerSemicontinuousOn
      (fun z : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm z))
      (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R)) :
    erealIntegral (μ : Measure X) g ≤ atTop.liminf (fun n => erealIntegral (μs n : Measure X) g) := by
  have hgw_meas : Measurable (fun w : WeakNormSpace d => g w.val) := by
    have heq : (fun w : WeakNormSpace d => g w.val) = g ∘ d.measurableEquiv.symm := by
      ext w; congr 1
      exact (congrArg WeakNormSpace.val (d.measurableEquiv.apply_symm_apply w)).symm
    rw [heq]
    exact hgm.comp d.measurableEquiv.symm.measurable
  have hUI_w := d.unifIntegrableWRT_toWeakNormProb
    ((EReal.continuous_toENNReal.comp continuous_neg).measurable.comp hgm) hUI
  have hres := erealIntegral_le_liminf_of_lowerSemicontinuousOn hμ hgw_meas hUI_w (by
    intro ε hε
    let δ : ℝ≥0∞ := min (ε / 2) 1
    have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hε.ne') one_pos
    have hδ_lt : δ < ε := by
      rcases eq_or_ne ε ∞ with rfl | hεtop
      · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε.ne' hεtop)
    obtain ⟨R, hR⟩ := hWT δ hδ_pos
    refine ⟨d.toWeakNormCLM '' Metric.closedBall (0 : X) R,
      d.isClosed_closedBall_weakNorm 0 R, ?_, ?_⟩
    · have hcont := d.continuousOn_weakNorm_to_weakSpace_of_isBounded
        (Metric.isBounded_closedBall (x := (0 : X)) (r := R))
      have hmaps : Set.MapsTo (fun w : WeakNormSpace d => toWeakSpace ℝ X w.val)
          (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)
          (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R) := by
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      intro w hw y hy
      have hwithin : Tendsto (fun u : WeakNormSpace d => toWeakSpace ℝ X u.val)
          (𝓝[d.toWeakNormCLM '' Metric.closedBall (0 : X) R] w)
          (𝓝[toWeakSpace ℝ X '' Metric.closedBall (0 : X) R] (toWeakSpace ℝ X w.val)) :=
        (hcont w hw).tendsto_nhdsWithin hmaps
      have hlsc := hg_wlsc R (toWeakSpace ℝ X w.val) (hmaps hw) y (by simpa using hy)
      simpa using hwithin.eventually hlsc
    · have hle : ∀ n, (d.toWeakNormProb (μs n) : Measure (WeakNormSpace d))
          (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)ᶜ ≤ δ := by
        intro n
        rw [d.toWeakNormProb_apply (μs n)
          (d.isClosed_closedBall_weakNorm 0 R).isOpen_compl.measurableSet,
          Set.preimage_compl, Set.preimage_image_eq _ d.toWeakNormCLM_injective]
        exact hR _ ⟨n, rfl⟩
      exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle)).trans_lt hδ_lt)
  simpa [d.erealIntegral_toWeakNormProb _ hgm] using hres

omit [SeparableSpace X] in
private theorem exists_isClosed_continuousOn_of_isWeaklyTight
    {Z : Type*} [TopologicalSpace Z] {f : X → Z} {μs : ℕ → ProbabilityMeasure X}
    (hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X)))
    (hf_wcont : ∀ R : ℝ, ContinuousOn
      (fun z : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm z))
      (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set (WeakNormSpace d), IsClosed A ∧
      ContinuousOn (fun w => f w.val) A ∧
      atTop.limsup (fun n => (d.toWeakNormProb (μs n) : Measure (WeakNormSpace d)) Aᶜ) < ε := by
  intro ε hε
  let δ : ℝ≥0∞ := min (ε / 2) 1
  have hδ_pos : 0 < δ := lt_min (ENNReal.half_pos hε.ne') one_pos
  have hδ_lt : δ < ε := by
    rcases eq_or_ne ε ∞ with rfl | hεtop
    · exact (min_le_right _ _).trans_lt ENNReal.one_lt_top
    · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hε.ne' hεtop)
  obtain ⟨R, hR⟩ := hWT δ hδ_pos
  refine ⟨d.toWeakNormCLM '' Metric.closedBall (0 : X) R,
    d.isClosed_closedBall_weakNorm 0 R, ?_, ?_⟩
  · have hcont := d.continuousOn_weakNorm_to_weakSpace_of_isBounded
      (Metric.isBounded_closedBall (x := (0 : X)) (r := R))
    have hmaps : Set.MapsTo (fun w : WeakNormSpace d => toWeakSpace ℝ X w.val)
        (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)
        (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R) := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    have hcomp := (hf_wcont R).comp hcont hmaps
    refine hcomp.congr (fun w _ => ?_)
    simp
  · have hle : ∀ n, (d.toWeakNormProb (μs n) : Measure (WeakNormSpace d))
        (d.toWeakNormCLM '' Metric.closedBall (0 : X) R)ᶜ ≤ δ := by
      intro n
      rw [d.toWeakNormProb_apply (μs n)
        (d.isClosed_closedBall_weakNorm 0 R).isOpen_compl.measurableSet,
        Set.preimage_compl, Set.preimage_image_eq _ d.toWeakNormCLM_injective]
      exact hR _ ⟨n, rfl⟩
    exact (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall hle)).trans_lt hδ_lt

/-- **Lemma 5.1.12(d), (5.1.33b)**: if `μ_n → μ` narrowly in `P(X_ϖ)` and `{μ_n}` is weakly
tight, then for every Borel `f : X → ℝ` with `|f|` uniformly integrable w.r.t. `{μ_n}` that is
weakly continuous on every bounded subset of `X`, `f` is integrable for `μ` and all `μ_n` and
`∫ f dμ_n → ∫ f dμ`. -/
theorem tendsto_integral_of_isWeaklyTight
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X)))
    {f : X → ℝ} (hfm : Measurable f)
    (hUI : UnifIntegrableWRT (fun x => ‖f x‖ₑ) (Set.range fun n => (μs n : Measure X)))
    (hf_wcont : ∀ R : ℝ, ContinuousOn
      (fun z : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm z))
      (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R)) :
    Integrable f (μ : Measure X) ∧ (∀ n, Integrable f (μs n : Measure X)) ∧
      Tendsto (fun n => ∫ x, f x ∂(μs n : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(μ : Measure X))) := by
  have hfw_meas : Measurable (fun w : WeakNormSpace d => f w.val) := by
    have heq : (fun w : WeakNormSpace d => f w.val) = f ∘ d.measurableEquiv.symm := by
      ext w; congr 1
      exact (congrArg WeakNormSpace.val (d.measurableEquiv.apply_symm_apply w)).symm
    rw [heq]
    exact hfm.comp d.measurableEquiv.symm.measurable
  have hUI_w := d.unifIntegrableWRT_toWeakNormProb hfm.enorm hUI
  have hres := tendsto_integral_of_continuousOn hμ hfw_meas hUI_w
    (d.exists_isClosed_continuousOn_of_isWeaklyTight hWT hf_wcont)
  rcases hres with ⟨hint_w, hint_nw, htend_w⟩
  have hint_pull : ∀ ν : ProbabilityMeasure X,
      Integrable (fun w : WeakNormSpace d => f w.val) (d.toWeakNormProb ν : Measure (WeakNormSpace d)) →
      Integrable f (ν : Measure X) := by
    intro ν h
    refine ⟨hfm.aestronglyMeasurable, ?_⟩
    have := h.2
    rwa [HasFiniteIntegral, d.lintegral_toWeakNormProb ν hfm.enorm] at this
  refine ⟨hint_pull μ hint_w, fun n => hint_pull (μs n) (hint_nw n), ?_⟩
  simpa [d.integral_toWeakNormProb _ hfm] using htend_w

/-- **Lemma 5.1.12(d), (5.1.33b)** for Borel extended-real tests. Uniform integrability of
the modulus gives a finite absolute integral for every law, including the limit. — codex -/
theorem tendsto_erealIntegral_of_isWeaklyTight
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X)))
    {f : X → EReal} (hfm : Measurable f)
    (hUI : UnifIntegrableWRT (fun x => (f x).abs) (Set.range fun n => (μs n : Measure X)))
    (hf : ∀ R : ℝ, ContinuousOn (fun z : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm z))
      (toWeakSpace ℝ X '' Metric.closedBall (0 : X) R)) :
    (∫⁻ x, (f x).abs ∂μ.toMeasure) < ∞ ∧ (∀ n, (∫⁻ x, (f x).abs ∂(μs n).toMeasure) < ∞) ∧
      Tendsto (fun n => erealIntegral (μs n) f) atTop (𝓝 (erealIntegral μ f)) := by
  have hval : Measurable (WeakNormSpace.val : WeakNormSpace d → X) := by
    have he : (d.measurableEquiv.symm : WeakNormSpace d → X) = WeakNormSpace.val := by
      funext w
      exact congrArg WeakNormSpace.val (d.measurableEquiv.apply_symm_apply w)
    rw [← he]
    exact d.measurableEquiv.symm.measurable
  have hm : Measurable (fun x => (f x).abs) := continuous_ereal_abs.measurable.comp hfm
  have hres := tendsto_erealIntegral_of_continuousOn (f := fun w => f w.val) hμ (hfm.comp hval)
    (d.unifIntegrableWRT_toWeakNormProb hm hUI)
    (d.exists_isClosed_continuousOn_of_isWeaklyTight hWT hf)
  simpa only [Function.comp_apply, d.lintegral_toWeakNormProb _ hm,
    d.erealIntegral_toWeakNormProb _ hfm] using hres

/-! #### Part (f): Characterization of weak narrow convergence via cylindrical functions -/

omit [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
  [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)] in
/-- Auxiliary finite-rank basis projection sequence approximating the identity strongly on any
separable Hilbert space (covering both finite- and infinite-dimensional spaces). -/
private theorem exists_basis_proj_tendsto_hat [Countable ι] :
    ∃ (k : ℕ → ℕ) (π : ∀ m, OrthonormalProj (k m) X),
      (∀ m (j : Fin (k m)), (π m).vec j ∈ Set.range d.basis) ∧
      ∀ x : X, Tendsto (fun m => (π m).hat x) atTop (𝓝 x) := by
  by_cases hfin : Finite ι
  · have : Fintype ι := Fintype.ofFinite ι
    let e := Fintype.equivFin ι
    let π₀ : OrthonormalProj (Fintype.card ι) X :=
      { vec := fun j => d.basis (e.symm j)
        orthonormal := d.basis.orthonormal.comp e.symm e.symm.injective }
    refine ⟨fun _ => Fintype.card ι, fun _ => π₀, fun _ j => ⟨e.symm j, rfl⟩, fun x => ?_⟩
    have hfix : π₀.hat x = x := by
      have hfin_sum : ∑ i : ι, d.basis.repr x i • d.basis i = x :=
        (hasSum_fintype _).unique (d.basis.hasSum_repr x)
      conv_rhs => rw [← hfin_sum]
      change ∑ j : Fin (Fintype.card ι), ⟪x, d.basis (e.symm j)⟫ • d.basis (e.symm j) =
        ∑ i : ι, d.basis.repr x i • d.basis i
      rw [← Equiv.sum_comp e.symm]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [d.basis.repr_apply_apply, real_inner_comm]
    simp [hfix]
  · have : Infinite ι := not_finite_iff_infinite.mp hfin
    have : Encodable ι := Encodable.ofCountable ι
    let e : ℕ ≃ ι := (Denumerable.ofEncodableOfInfinite ι).eqv.symm
    let π : ∀ m : ℕ, OrthonormalProj m X := fun m =>
      { vec := fun j => d.basis (e j.1)
        orthonormal := d.basis.orthonormal.comp (fun j : Fin m => e j.1)
          (e.injective.comp Fin.val_injective) }
    refine ⟨id, π, fun m j => ⟨e j.1, rfl⟩, fun x => ?_⟩
    have hsum : HasSum (fun n : ℕ => ⟪x, d.basis (e n)⟫ • d.basis (e n)) x := by
      have h2 := (Equiv.hasSum_iff e).mpr (d.basis.hasSum_repr x)
      refine h2.congr_fun (fun n => ?_)
      rw [Function.comp_apply, d.basis.repr_apply_apply, real_inner_comm]
    refine hsum.tendsto_sum_nat.congr (fun m => ?_)
    change ∑ n ∈ Finset.range m, ⟪x, d.basis (e n)⟫ • d.basis (e n) =
      ∑ j : Fin m, ⟪x, d.basis (e j.1)⟫ • d.basis (e j.1)
    rw [← Fin.sum_univ_eq_sum_range]

omit [SeparableSpace X] [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)] in
/-- Uniqueness `(5.1.36)`: two Borel probability measures on `X` that have the same integrals
against all basis-aligned cylindrical functions coincide. -/
theorem eq_of_forall_cylindrical_integral_eq [Countable ι]
    {μ₁ μ₂ : ProbabilityMeasure X}
    (h : ∀ φ : CylindricalFun X, (∀ j, φ.proj.vec j ∈ Set.range d.basis) →
      ∫ x, φ x ∂(μ₁ : Measure X) = ∫ x, φ x ∂(μ₂ : Measure X)) :
    μ₁ = μ₂ := by
  obtain ⟨k, π, hπ_basis, hπ_hat⟩ := d.exists_basis_proj_tendsto_hat
  -- Step 1: for every `m`, the push-forwards along `π m` coincide by Remark 5.1.6.
  have hproj_eq : ∀ m : ℕ,
      μ₁.map (π m).toCLM = μ₂.map (π m).toCLM := by
    intro m
    let ν₁ := μ₁.map (π m).toCLM
    let ν₂ := μ₂.map (π m).toCLM
    have hconst : Tendsto (fun _ : ℕ => ν₁) atTop (𝓝 ν₂) := by
      rw [tendsto_probabilityMeasure_iff_forall_testFunction]
      intro ψ
      let φ : CylindricalFun X :=
        ⟨k m, π m, ψ, ψ.contDiff, ψ.hasCompactSupport⟩
      have heq_int : ∫ y, ψ y ∂(ν₁ : Measure (EuclideanSpace ℝ (Fin (k m)))) =
          ∫ y, ψ y ∂(ν₂ : Measure (EuclideanSpace ℝ (Fin (k m)))) := by
        rw [ProbabilityMeasure.toMeasure_map μ₁,
          ProbabilityMeasure.toMeasure_map μ₂,
          integral_map (π m).toCLM.continuous.aemeasurable ψ.contDiff.continuous.aestronglyMeasurable,
          integral_map (π m).toCLM.continuous.aemeasurable ψ.contDiff.continuous.aestronglyMeasurable]
        exact h φ (hπ_basis m)
      rw [heq_int]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique tendsto_const_nhds hconst
  -- Step 2: for every bounded continuous `f : X →ᵇ ℝ`, `∫ f dμ₁ = ∫ f dμ₂` by DCT along `(π m).hat`.
  have hint_eq : ∀ f : BoundedContinuousFunction X ℝ,
      ∫ x, f x ∂(μ₁ : Measure X) = ∫ x, f x ∂(μ₂ : Measure X) := by
    intro f
    have hstep : ∀ m : ℕ,
        ∫ x, f ((π m).hat x) ∂(μ₁ : Measure X) = ∫ x, f ((π m).hat x) ∂(μ₂ : Measure X) := by
      intro m
      have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin (k m)) => f ((π m).adjoint y)) :=
        f.continuous.comp (π m).adjointCLM.continuous
      have h1 : ∫ x, f ((π m).hat x) ∂(μ₁ : Measure X) =
          ∫ y, f ((π m).adjoint y) ∂((μ₁.map (π m).toCLM :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin (k m)))) :
              Measure (EuclideanSpace ℝ (Fin (k m)))) := by
        rw [ProbabilityMeasure.toMeasure_map μ₁,
          integral_map (π m).toCLM.continuous.aemeasurable hcont.aestronglyMeasurable]
        rfl
      have h2 : ∫ x, f ((π m).hat x) ∂(μ₂ : Measure X) =
          ∫ y, f ((π m).adjoint y) ∂((μ₂.map (π m).toCLM :
            ProbabilityMeasure (EuclideanSpace ℝ (Fin (k m)))) :
              Measure (EuclideanSpace ℝ (Fin (k m)))) := by
        rw [ProbabilityMeasure.toMeasure_map μ₂,
          integral_map (π m).toCLM.continuous.aemeasurable hcont.aestronglyMeasurable]
        rfl
      rw [h1, h2, hproj_eq m]
    have ht1 : Tendsto (fun m => ∫ x, f ((π m).hat x) ∂(μ₁ : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(μ₁ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun m => (f.continuous.comp (π m).hat.continuous).aestronglyMeasurable)
        (integrable_const _)
        (fun m => Eventually.of_forall fun x => f.norm_coe_le_norm _)
        (Eventually.of_forall fun x => f.continuous.continuousAt.tendsto.comp (hπ_hat x))
    have ht2 : Tendsto (fun m => ∫ x, f ((π m).hat x) ∂(μ₂ : Measure X)) atTop
        (𝓝 (∫ x, f x ∂(μ₂ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
        (fun m => (f.continuous.comp (π m).hat.continuous).aestronglyMeasurable)
        (integrable_const _)
        (fun m => Eventually.of_forall fun x => f.norm_coe_le_norm _)
        (Eventually.of_forall fun x => f.continuous.continuousAt.tendsto.comp (hπ_hat x))
    simp_rw [hstep] at ht1
    exact tendsto_nhds_unique ht1 ht2
  -- Step 3: conclude `μ₁ = μ₂` since `ProbabilityMeasure X` is `T2Space`.
  have hconst : Tendsto (fun _ : ℕ => μ₁) atTop (𝓝 μ₂) := by
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro f
    simp [hint_eq f]
  exact tendsto_nhds_unique tendsto_const_nhds hconst

/-- **Lemma 5.1.12(f), (5.1.35)**: under weak tightness `(5.1.32)`, narrow convergence
`μ_n → μ` in `P(X_ϖ)` is equivalent to convergence `∫ φ dμ_n → ∫ φ dμ` for every cylindrical
function `φ ∈ Cyl(X)`. -/
theorem tendsto_weakNormProb_iff_forall_cylindrical [Countable ι]
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X))) :
    Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)) ↔
      ∀ φ : CylindricalFun X,
        Tendsto (fun n => ∫ x, φ x ∂(μs n : Measure X)) atTop
          (𝓝 (∫ x, φ x ∂(μ : Measure X))) := by
  constructor
  · intro hμ φ
    obtain ⟨C, hC⟩ := φ.bounded
    have hUI : UnifIntegrableWRT (fun x => ‖φ x‖ₑ) (Set.range fun n => (μs n : Measure X)) := by
      intro ε _
      refine ⟨(max C 0 + 1).toNNReal, fun ν _ => ?_⟩
      have hempty : {x : X | (((max C 0 + 1).toNNReal : ℝ≥0) : ℝ≥0∞) ≤ ‖φ x‖ₑ} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        rw [Real.enorm_eq_ofReal_abs]
        have hlt : |φ x| < max C 0 + 1 := (hC x).trans_lt (by linarith [le_max_left C 0])
        have hpos : (0 : ℝ) < max C 0 + 1 := by positivity
        change ENNReal.ofReal |φ x| < ENNReal.ofReal (max C 0 + 1)
        exact ENNReal.ofReal_lt_ofReal_iff hpos |>.mpr hlt
      rw [hempty, Measure.restrict_empty, lintegral_zero_measure]
      exact bot_le
    exact (d.tendsto_integral_of_isWeaklyTight hμ hWT φ.contDiff.continuous.measurable hUI
      (fun _ => φ.continuous_weakSpace.continuousOn)).2.2
  · intro hcyl
    -- By Part (c), the sequence lies in a compact subset `K` of `ProbabilityMeasure (WeakNormSpace d)`.
    let K : Set (ProbabilityMeasure (WeakNormSpace d)) :=
      closure (d.toWeakNormProb '' Set.range μs)
    have hWT_img : IsWeaklyTight ((fun ν : ProbabilityMeasure X => (ν : Measure X)) '' Set.range μs) := by
      have heq : (fun ν : ProbabilityMeasure X => (ν : Measure X)) '' Set.range μs =
          Set.range (fun n => (μs n : Measure X)) := by
        ext m; simp [Set.mem_image, Set.mem_range]
      rwa [heq]
    have hK_compact : IsCompact K := d.isCompact_closure_of_isWeaklyTight hWT_img
    have hmem : ∀ᶠ n in atTop, d.toWeakNormProb (μs n) ∈ K :=
      Eventually.of_forall fun n => subset_closure ⟨μs n, ⟨n, rfl⟩, rfl⟩
    refine hK_compact.tendsto_nhds_of_unique_mapClusterPt hmem (fun ν _ hν_cl => ?_)
    -- Show the cluster point `ν` equals `d.toWeakNormProb μ` by checking basis-aligned cylinders.
    let μ' : ProbabilityMeasure X := d.ofWeakNormProb ν
    have hν_eq : d.toWeakNormProb μ' = ν := d.toWeakNormProb_ofWeakNormProb ν
    suffices hμ'_eq : μ' = μ by rw [← hν_eq, hμ'_eq]
    refine d.eq_of_forall_cylindrical_integral_eq (fun φ hφ_basis => ?_)
    -- `φ` is bounded and globally continuous on `WeakNormSpace d`.
    obtain ⟨C, hC⟩ := φ.bounded
    have hcont_w : Continuous (fun w : WeakNormSpace d => φ w.val) :=
      φ.continuous_weakNorm d (fun j => Submodule.subset_span (hφ_basis j))
    let F : BoundedContinuousFunction (WeakNormSpace d) ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun w => φ w.val, hcont_w⟩ (2 * max C 0)
        (fun w₁ w₂ => by
          change dist (φ w₁.val) (φ w₂.val) ≤ 2 * max C 0
          rw [Real.dist_eq]
          have h1 : |φ w₁.val| ≤ max C 0 := (hC w₁.val).trans (le_max_left _ _)
          have h2 : |φ w₂.val| ≤ max C 0 := (hC w₂.val).trans (le_max_left _ _)
          linarith [abs_sub (φ w₁.val) (φ w₂.val)])
    let evalF : ProbabilityMeasure (WeakNormSpace d) → ℝ :=
      fun ρ => ∫ w, F w ∂(ρ : Measure (WeakNormSpace d))
    have hevalF_cont : Continuous evalF :=
      ProbabilityMeasure.continuous_integral_boundedContinuousFunction F
    have hcl_val : ClusterPt (evalF ν)
        (Filter.map (fun n => evalF (d.toWeakNormProb (μs n))) atTop) := by
      have hmap : Filter.map (fun n => evalF (d.toWeakNormProb (μs n))) atTop =
          Filter.map evalF (Filter.map (fun n => d.toWeakNormProb (μs n)) atTop) := by
        rw [Filter.map_map]; rfl
      rw [hmap]
      exact hν_cl.map hevalF_cont.continuousAt tendsto_map
    have htend_val : Tendsto (fun n => evalF (d.toWeakNormProb (μs n))) atTop
        (𝓝 (evalF (d.toWeakNormProb μ))) := by
      have heq_n : ∀ n, evalF (d.toWeakNormProb (μs n)) = ∫ x, φ x ∂(μs n : Measure X) :=
        fun n => d.integral_toWeakNormProb (μs n) φ.contDiff.continuous.measurable
      have heq_μ : evalF (d.toWeakNormProb μ) = ∫ x, φ x ∂(μ : Measure X) :=
        d.integral_toWeakNormProb μ φ.contDiff.continuous.measurable
      simp_rw [heq_n, heq_μ]
      exact hcyl φ
    have heq_eval : evalF ν = evalF (d.toWeakNormProb μ) := by
      have hne : (𝓝 (evalF ν) ⊓ 𝓝 (evalF (d.toWeakNormProb μ))).NeBot :=
        ClusterPt.mono hcl_val htend_val
      exact eq_of_nhds_neBot hne
    have h1 : evalF ν = ∫ x, φ x ∂(μ' : Measure X) := by
      rw [← hν_eq]
      exact d.integral_toWeakNormProb μ' φ.contDiff.continuous.measurable
    have h2 : evalF (d.toWeakNormProb μ) = ∫ x, φ x ∂(μ : Measure X) :=
      d.integral_toWeakNormProb μ φ.contDiff.continuous.measurable
    rw [← h1, ← h2]
    exact heq_eval

end ProbMeasures

end WeakNormData

end Lemma5112

end GradientFlows
