module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic

/-!
# Approximate limits and approximate differentials in Euclidean spaces

Formalisation of Section 5.5, Definition 5.5.1 and Remark 5.5.2 (pp. 128–129) of
Ambrosio, Gigli and Savaré, *Gradient Flows in Metric Spaces and in the Space of Probability
Measures*, second edition (2008). Written by antigravity.

We work on an arbitrary finite-dimensional real normed space `E` equipped with an additive Haar
measure `μ` (in particular, `ℝᵈ` with Lebesgue measure `volume`) and a real normed space `F`
(or metric space for approximate limits).

## Main definitions

* `HasDensity μ s x θ`: the set `s` has density `θ` at `x` with respect to `μ`, i.e.,
  `μ (s ∩ closedBall x r) / μ (closedBall x r) → θ` as `r → 0⁺`.
* `HasApproxLimitAt μ f z x`: Definition 5.5.1 for the approximate limit `f̃(x) = z` via an
  auxiliary function `g` continuous at `x` with `g x = z` and `HasDensity μ {y | f y ≠ g y} x 0`.
* `HasApproxFDerivAt μ f z L x`: Definition 5.5.1 for the approximate differential `∇̃f(x) = L`
  (with approximate limit `z`) via an auxiliary function `g` with `HasFDerivAt g L x`, `g x = z`,
  and `HasDensity μ {y | f y ≠ g y} x 0`.
* `ApproxLimitAt`, `approxLimit`, `ApproxDifferentiableAt`, `approxFDeriv`: predicates and
  chosen values for `f̃(x)` and `∇̃f(x)`.

## Main results

* `HasApproxLimitAt.unique` and `HasApproxFDerivAt.unique`: well-posedness of the approximate
  limit and approximate differential.
* `hasApproxLimitAt_iff_hasDensity_zero`, `hasApproxFDerivAt_iff_hasDensity_zero`, and
  `hasApproxFDerivAt_iff_hasDensity_zero_div`: equivalence of Definition 5.5.1 with the classical
  intrinsic (Federer) definitions.
* `hasApproxLimitAt_congr_of_hasDensity_one`, `hasApproxFDerivAt_congr_of_hasDensity_one`,
  `ae_hasApproxLimitAt_congr_of_eqOn`, `ae_hasApproxFDerivAt_congr_of_eqOn`: the locality
  principle.
* `ae_hasDensity_one` and `ae_hasApproxLimitAt_of_aemeasurable`: Remark 5.5.2 (Lebesgue density
  points and a.e. existence of approximate limits equal to `f` a.e. for measurable functions).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

/-! ### Section 1: Lebesgue density -/

section Density

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- A set `s ⊆ E` has density `θ` at `x` with respect to `μ` if
`μ (s ∩ closedBall x r) / μ (closedBall x r) → θ` as `r → 0⁺`. -/
def HasDensity (μ : Measure E) (s : Set E) (x : E) (θ : ℝ≥0∞) : Prop :=
  Tendsto (fun r : ℝ => μ (s ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 θ)

theorem hasDensity_empty (μ : Measure E) (x : E) : HasDensity μ ∅ x 0 := by
  simp [HasDensity]

theorem hasDensity_zero_mono {μ : Measure E} {s t : Set E} {x : E}
    (hst : s ⊆ t) (ht : HasDensity μ t x 0) : HasDensity μ s x 0 := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun r => ?_)
  exact ENNReal.div_le_div_right (measure_mono (Set.inter_subset_inter_left _ hst)) _

theorem hasDensity_zero_union {μ : Measure E} {s t : Set E} {x : E}
    (hs : HasDensity μ s x 0) (ht : HasDensity μ t x 0) : HasDensity μ (s ∪ t) x 0 := by
  have hsum : Tendsto (fun r : ℝ =>
      μ (s ∩ closedBall x r) / μ (closedBall x r) +
      μ (t ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using hs.add ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun r => ?_)
  rw [← ENNReal.add_div, Set.union_inter_distrib_right]
  exact ENNReal.div_le_div_right (measure_union_le _ _) _

theorem hasDensity_zero_of_measure_zero {μ : Measure E} {s : Set E} {x : E}
    (hs : μ s = 0) : HasDensity μ s x 0 := by
  have hzero : (fun r : ℝ => μ (s ∩ closedBall x r) / μ (closedBall x r)) = fun _ => 0 := by
    ext r
    have h0 : μ (s ∩ closedBall x r) = 0 :=
      measure_mono_null Set.inter_subset_left hs
    simp [h0]
  rw [HasDensity, hzero]
  exact tendsto_const_nhds

theorem hasDensity_congr_of_eventuallyEq {μ : Measure E} {s t : Set E} {x : E} {θ : ℝ≥0∞}
    (hst : s =ᶠ[𝓝 x] t) : HasDensity μ s x θ ↔ HasDensity μ t x θ := by
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff_ball.mp hst
  have hev : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (s ∩ closedBall x r) / μ (closedBall x r) =
      μ (t ∩ closedBall x r) / μ (closedBall x r) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    congr 2
    ext y
    constructor <;> rintro ⟨hy1, hy2⟩
    · have hyb : y ∈ ball x r₀ := (Metric.mem_closedBall.mp hy2).trans_lt hr.2
      exact ⟨(hball y hyb).mp hy1, hy2⟩
    · have hyb : y ∈ ball x r₀ := (Metric.mem_closedBall.mp hy2).trans_lt hr.2
      exact ⟨(hball y hyb).mpr hy1, hy2⟩
  exact tendsto_congr' hev

/-- If `μ (closedBall x r)` is strictly positive and finite for small `r > 0` and `s` has
density `0` at `x`, then `sᶜ` meets every closed ball `closedBall x r` (`r > 0`). -/
theorem exists_notMem_closedBall_of_hasDensity_zero {μ : Measure E} {s : Set E} {x : E}
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (closedBall x r))
    (hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < ∞)
    (hs : HasDensity μ s x 0) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    ∃ y ∈ closedBall x r₀, y ∉ s := by
  have hlt : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (s ∩ closedBall x r) / μ (closedBall x r) < 1 :=
    hs.eventually (Iio_mem_nhds zero_lt_one)
  have hIoo : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Set.Ioo (0 : ℝ) r₀ := Ioo_mem_nhdsGT hr₀
  have hcomb : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      r ∈ Set.Ioo (0 : ℝ) r₀ ∧ 0 < μ (closedBall x r) ∧ μ (closedBall x r) < ∞ ∧
      μ (s ∩ closedBall x r) / μ (closedBall x r) < 1 :=
    hIoo.and (hpos.and (hfin.and hlt))
  obtain ⟨r, hr_Ioo, hr_pos, hr_fin, hr_lt⟩ := hcomb.exists
  have hne : μ (s ∩ closedBall x r) < μ (closedBall x r) := by
    have hmul := (ENNReal.div_lt_iff (Or.inl hr_pos.ne') (Or.inl hr_fin.ne)).mp hr_lt
    simpa using hmul
  by_contra hall
  push Not at hall
  have hsub : closedBall x r ⊆ s ∩ closedBall x r := fun y hy =>
    ⟨hall y (closedBall_subset_closedBall hr_Ioo.2.le hy), hy⟩
  exact not_le_of_gt hne (measure_mono hsub)

/-- For a null-measurable set `s`, having density `0` for `sᶜ` is equivalent to having density `1`
for `s`, provided `0 < μ (closedBall x r) < ∞` for small `r > 0`. -/
theorem hasDensity_zero_compl_iff_one {μ : Measure E} {s : Set E} {x : E}
    (hs : NullMeasurableSet s μ)
    (hpos : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (closedBall x r))
    (hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < ∞) :
    HasDensity μ sᶜ x 0 ↔ HasDensity μ s x 1 := by
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      μ (s ∩ closedBall x r) / μ (closedBall x r) +
      μ (sᶜ ∩ closedBall x r) / μ (closedBall x r) = 1 := by
    filter_upwards [hpos, hfin] with r hr_pos hr_fin
    rw [← ENNReal.add_div,
      Set.inter_comm s, Set.inter_comm sᶜ, ← Set.sdiff_eq,
      measure_inter_add_sdiff₀ (closedBall x r) hs,
      ENNReal.div_self hr_pos.ne' hr_fin.ne]
  constructor
  · intro h0
    have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μ (s ∩ closedBall x r) / μ (closedBall x r) =
        1 - μ (sᶜ ∩ closedBall x r) / μ (closedBall x r) := by
      filter_upwards [heq] with r hr
      have hne : μ (sᶜ ∩ closedBall x r) / μ (closedBall x r) ≠ ∞ := by
        intro htop
        rw [htop, add_top] at hr
        exact ENNReal.top_ne_one hr
      exact ENNReal.eq_sub_of_add_eq hne hr
    have ht : Tendsto (fun r => 1 - μ (sᶜ ∩ closedBall x r) / μ (closedBall x r))
        (𝓝[>] 0) (𝓝 (1 - 0)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h0 (Or.inl ENNReal.one_ne_top)
    rw [tsub_zero] at ht
    exact ht.congr' (hsub.mono fun _ h => h.symm)
  · intro h1
    have hsub : ∀ᶠ r in 𝓝[>] (0 : ℝ),
        μ (sᶜ ∩ closedBall x r) / μ (closedBall x r) =
        1 - μ (s ∩ closedBall x r) / μ (closedBall x r) := by
      filter_upwards [heq] with r hr
      have hne : μ (s ∩ closedBall x r) / μ (closedBall x r) ≠ ∞ := by
        intro htop
        rw [htop, top_add] at hr
        exact ENNReal.top_ne_one hr
      rw [add_comm] at hr
      exact ENNReal.eq_sub_of_add_eq hne hr
    have ht : Tendsto (fun r => 1 - μ (s ∩ closedBall x r) / μ (closedBall x r))
        (𝓝[>] 0) (𝓝 (1 - 1)) :=
      ENNReal.Tendsto.sub tendsto_const_nhds h1 (Or.inl ENNReal.one_ne_top)
    rw [tsub_self] at ht
    exact ht.congr' (hsub.mono fun _ h => h.symm)

end Density

/-! ### Section 2: Dyadic-annulus helper for classical equivalences -/

section AnnulusHelper

variable {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]

/-- Core annulus construction behind the classical equivalences of Definition 5.5.1:
given a family of sets `A : ℕ → Set E` each of density `0` at `x`, there exist radii
`r : ℕ → ℝ` strictly decreasing to `0` (`0 < r k`) such that the union of annular pieces
`⋃ k, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))` has density `0` at `x`. -/
private theorem exists_radii_annulus_hasDensity_zero {μ : Measure E} {x : E}
    (A : ℕ → Set E) (hA : ∀ k, HasDensity μ (A k) x 0) :
    ∃ r : ℕ → ℝ,
      (∀ k, 0 < r k) ∧
      (∀ k, r (k + 1) < r k / 2) ∧
      HasDensity μ (⋃ k : ℕ, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))) x 0 := by
  have hδ : ∀ k : ℕ, ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t ≤ δ → μ (A k ∩ closedBall x t) / μ (closedBall x t) ≤ (2 : ℝ≥0∞)⁻¹ ^ k := by
    intro k
    have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ k :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) k
    have hev := (hA k).eventually (Iio_mem_nhds hpos)
    rw [eventually_nhdsWithin_iff] at hev
    obtain ⟨δ, hδpos, hδball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨δ / 2, half_pos hδpos, fun t ht0 htδ => ?_⟩
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]
      linarith
    exact (hδball ht_dist ht0).le
  choose δ hδpos hδbound using hδ
  let r : ℕ → ℝ := Nat.rec (δ 0) (fun k rk => min (rk / 3) (δ (k + 1)))
  have hr_pos : ∀ k, 0 < r k := by
    intro k
    induction k with
    | zero => exact hδpos 0
    | succ k ih => exact lt_min (by linarith) (hδpos (k + 1))
  have hr_le_δ : ∀ k, r k ≤ δ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => exact min_le_right _ _
  have hr_step : ∀ k, r (k + 1) < r k / 2 := by
    intro k
    calc r (k + 1) ≤ r k / 3 := min_le_left _ _
      _ < r k / 2 := by linarith [hr_pos k]
  have hr_anti : Antitone r := antitone_nat_of_succ_le (fun k => by linarith [hr_step k, hr_pos k])
  have hr_tendsto : Tendsto r atTop (𝓝 0) := by
    have hbound : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k * r 0 := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc r (k + 1) ≤ r k / 2 := (hr_step k).le
          _ ≤ ((1 / 2 : ℝ) ^ k * r 0) / 2 := by linarith
          _ = (1 / 2 : ℝ) ^ (k + 1) * r 0 := by ring
    refine squeeze_zero (fun k => (hr_pos k).le) hbound ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 0)
  refine ⟨r, hr_pos, hr_step, ?_⟩
  set U : Set E := ⋃ k : ℕ, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))
  rw [HasDensity, ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => (2 : ℝ≥0∞)⁻¹ ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofNat_ne_top)
  obtain ⟨M, hM⟩ := (hpow.eventually (Iio_mem_nhds hε)).exists
  filter_upwards [Ioo_mem_nhdsGT (hr_pos M)] with t ⟨ht0, htM⟩
  have hex_lt : ∃ n : ℕ, r n < t := (hr_tendsto.eventually (Iio_mem_nhds ht0)).exists
  let n₀ := @Nat.find (fun n => r n < t) (Classical.decPred _) hex_lt
  have hn₀_lt : r n₀ < t := @Nat.find_spec (fun n => r n < t) (Classical.decPred _) hex_lt
  have hn₀_gt_M : M < n₀ := by
    by_contra hle
    push Not at hle
    have : r M ≤ r n₀ := hr_anti hle
    linarith
  let m := n₀ - 1
  have hm_ge_M : M ≤ m := Nat.le_sub_one_of_lt hn₀_gt_M
  have ht_le_rm : t ≤ r m := by
    by_contra hlt
    push Not at hlt
    have : n₀ ≤ m := @Nat.find_min' (fun n => r n < t) (Classical.decPred _) hex_lt m hlt
    omega
  have hU_sub : U ∩ closedBall x t ⊆
      ⋃ k : ℕ, A (m + k) ∩ closedBall x (min t (r (m + k))) := by
    intro y ⟨hyU, hyt⟩
    rcases Set.mem_iUnion.mp hyU with ⟨j, hyAj, hy_le, hy_gt⟩
    have hjm : m ≤ j := by
      by_contra hlt
      push Not at hlt
      have hj1 : j + 1 ≤ m := hlt
      have hle : t ≤ r (j + 1) := ht_le_rm.trans (hr_anti hj1)
      exact hy_gt (closedBall_subset_closedBall hle hyt)
    refine Set.mem_iUnion.mpr ⟨j - m, ?_⟩
    have hmj : m + (j - m) = j := Nat.add_sub_of_le hjm
    rw [hmj]
    refine ⟨hyAj, ?_⟩
    rw [Metric.mem_closedBall, le_min_iff]
    exact ⟨Metric.mem_closedBall.mp hyt, Metric.mem_closedBall.mp hy_le⟩
  have hterm : ∀ k : ℕ,
      μ (A (m + k) ∩ closedBall x (min t (r (m + k)))) / μ (closedBall x t) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (m + k) := by
    intro k
    let tk := min t (r (m + k))
    have htk_pos : 0 < tk := lt_min ht0 (hr_pos (m + k))
    have htk_le_δ : tk ≤ δ (m + k) := (min_le_right _ _).trans (hr_le_δ (m + k))
    have htk_le_t : tk ≤ t := min_le_left _ _
    have hball_le : μ (closedBall x tk) ≤ μ (closedBall x t) :=
      measure_mono (closedBall_subset_closedBall htk_le_t)
    calc μ (A (m + k) ∩ closedBall x tk) / μ (closedBall x t)
        ≤ μ (A (m + k) ∩ closedBall x tk) / μ (closedBall x tk) :=
          ENNReal.div_le_div_left hball_le _
      _ ≤ (2 : ℝ≥0∞)⁻¹ ^ (m + k) := hδbound (m + k) tk htk_pos htk_le_δ
  have hdiv_sum : μ (U ∩ closedBall x t) / μ (closedBall x t) ≤
      ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k) := by
    calc μ (U ∩ closedBall x t) / μ (closedBall x t)
        ≤ μ (⋃ k : ℕ, A (m + k) ∩ closedBall x (min t (r (m + k)))) / μ (closedBall x t) :=
          ENNReal.div_le_div_right (measure_mono hU_sub) _
      _ ≤ (∑' k : ℕ, μ (A (m + k) ∩ closedBall x (min t (r (m + k))))) / μ (closedBall x t) :=
          ENNReal.div_le_div_right (measure_iUnion_le _) _
      _ = ∑' k : ℕ, μ (A (m + k) ∩ closedBall x (min t (r (m + k)))) / μ (closedBall x t) := by
          simp_rw [ENNReal.div_eq_inv_mul, ENNReal.tsum_mul_left]
      _ ≤ ∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k) := ENNReal.tsum_le_tsum hterm
  have hgeom : (∑' k : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (m + k)) = 2 * (2 : ℝ≥0∞)⁻¹ ^ m := by
    simp_rw [pow_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    rw [mul_comm]
    congr 1
    rw [show (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ from by
      have h12 : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := by
        rw [← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]
      exact ENNReal.sub_eq_of_eq_add (ENNReal.inv_ne_top.mpr two_ne_zero) h12.symm]
    exact inv_inv (2 : ℝ≥0∞)
  calc μ (U ∩ closedBall x t) / μ (closedBall x t)
      ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ m := hdiv_sum.trans_eq hgeom
    _ ≤ 2 * (2 : ℝ≥0∞)⁻¹ ^ M := by
        exact mul_le_mul_right (pow_le_pow_right_of_le_one' (by norm_num : (2 : ℝ≥0∞)⁻¹ ≤ 1) hm_ge_M) _
    _ ≤ ε := hM.le

end AnnulusHelper

/-! ### Section 3: Approximate limits and differentials (Definition 5.5.1 & Remark 5.5.2) -/

section ApproxDef

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
variable {F : Type*}

/-- **Definition 5.5.1 (Approximate limit)**: `f : E → F` has approximate limit `z` at `x`
with respect to `μ` if there exists `g : E → F` continuous at `x` with `g x = z` such that
`{y | f y ≠ g y}` has density `0` at `x`. -/
def HasApproxLimitAt [TopologicalSpace F] (μ : Measure E) (f : E → F) (z : F) (x : E) : Prop :=
  ∃ g : E → F, ContinuousAt g x ∧ g x = z ∧ HasDensity μ {y | f y ≠ g y} x 0

/-- Predicate asserting that `f` has an approximate limit at `x`. -/
def ApproxLimitAt [TopologicalSpace F] (μ : Measure E) (f : E → F) (x : E) : Prop :=
  ∃ z : F, HasApproxLimitAt μ f z x

/-- The approximate limit `f̃(x)` of `f` at `x` (returning `0` when it does not exist). -/
noncomputable def approxLimit [TopologicalSpace F] [Zero F]
    (μ : Measure E) (f : E → F) (x : E) : F :=
  open Classical in
  if h : ApproxLimitAt μ f x then Classical.choose h else 0

theorem ContinuousAt.hasApproxLimitAt [TopologicalSpace F] {μ : Measure E} {f : E → F} {x : E}
    (hf : ContinuousAt f x) : HasApproxLimitAt μ f (f x) x :=
  ⟨f, hf, rfl, by simpa using hasDensity_empty μ x⟩

theorem HasApproxLimitAt.congr_of_hasDensity_zero [TopologicalSpace F]
    {μ : Measure E} {f g : E → F} {z : F} {x : E}
    (hf : HasApproxLimitAt μ f z x) (hfg : HasDensity μ {y | f y ≠ g y} x 0) :
    HasApproxLimitAt μ g z x := by
  rcases hf with ⟨h, hh, hhx, hfh⟩
  refine ⟨h, hh, hhx, hasDensity_zero_mono ?_ (hasDensity_zero_union hfg hfh)⟩
  intro y hy
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
  exact hy (hnot.1.symm.trans hnot.2)

/-- Open-set / germ invariance of approximate limits. -/
theorem hasApproxLimitAt_congr_of_eventuallyEq [TopologicalSpace F]
    {μ : Measure E} {f g : E → F} {z : F} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : HasApproxLimitAt μ f z x ↔ HasApproxLimitAt μ g z x := by
  have hdens : HasDensity μ {y | f y ≠ g y} x 0 := by
    rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
    · exact hasDensity_empty μ x
    · filter_upwards [hfg] with y hy
      simp [hy]
  have hdens' : HasDensity μ {y | g y ≠ f y} x 0 := by
    simpa [ne_comm] using hdens
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hdens, fun hg => hg.congr_of_hasDensity_zero hdens'⟩

section ApproxFDerivDef

variable [NormedSpace ℝ E]

/-- **Definition 5.5.1 (Approximate differential)**: `f : E → F` has approximate differential `L`
(with approximate limit `z`) at `x` with respect to `μ` if there exists `g : E → F` Fréchet
differentiable at `x` with `HasFDerivAt g L x`, `g x = z`, and `HasDensity μ {y | f y ≠ g y} x 0`. -/
def HasApproxFDerivAt [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (f : E → F) (z : F) (L : E →L[ℝ] F) (x : E) : Prop :=
  ∃ g : E → F, HasFDerivAt g L x ∧ g x = z ∧ HasDensity μ {y | f y ≠ g y} x 0

/-- Predicate asserting that `f` is approximately differentiable at `x`. -/
def ApproxDifferentiableAt [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (f : E → F) (x : E) : Prop :=
  ∃ z L, HasApproxFDerivAt μ f z L x

/-- The approximate differential `∇̃f(x)` of `f` at `x` (returning `0` when not approximately
differentiable). -/
noncomputable def approxFDeriv [NormedAddCommGroup F] [NormedSpace ℝ F]
    (μ : Measure E) (f : E → F) (x : E) : E →L[ℝ] F :=
  open Classical in
  if h : ApproxDifferentiableAt μ f x then Classical.choose (Classical.choose_spec h) else 0

theorem HasFDerivAt.hasApproxFDerivAt [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f : E → F} {L : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f L x) : HasApproxFDerivAt μ f (f x) L x :=
  ⟨f, hf, rfl, by simpa using hasDensity_empty μ x⟩

theorem HasApproxFDerivAt.hasApproxLimitAt [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f : E → F} {z : F} {L : E →L[ℝ] F} {x : E}
    (hf : HasApproxFDerivAt μ f z L x) : HasApproxLimitAt μ f z x := by
  rcases hf with ⟨g, hg, hgx, hdens⟩
  exact ⟨g, hg.continuousAt, hgx, hdens⟩

theorem HasApproxFDerivAt.congr_of_hasDensity_zero [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f g : E → F} {z : F} {L : E →L[ℝ] F} {x : E}
    (hf : HasApproxFDerivAt μ f z L x) (hfg : HasDensity μ {y | f y ≠ g y} x 0) :
    HasApproxFDerivAt μ g z L x := by
  rcases hf with ⟨h, hh, hhx, hfh⟩
  refine ⟨h, hh, hhx, hasDensity_zero_mono ?_ (hasDensity_zero_union hfg hfh)⟩
  intro y hy
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
  exact hy (hnot.1.symm.trans hnot.2)

/-- Open-set / germ invariance of approximate differentials. -/
theorem hasApproxFDerivAt_congr_of_eventuallyEq [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure E} {f g : E → F} {z : F} {L : E →L[ℝ] F} {x : E}
    (hfg : f =ᶠ[𝓝 x] g) : HasApproxFDerivAt μ f z L x ↔ HasApproxFDerivAt μ g z L x := by
  have hdens : HasDensity μ {y | f y ≠ g y} x 0 := by
    rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
    · exact hasDensity_empty μ x
    · filter_upwards [hfg] with y hy
      simp [hy]
  have hdens' : HasDensity μ {y | g y ≠ f y} x 0 := by
    simpa [ne_comm] using hdens
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hdens, fun hg => hg.congr_of_hasDensity_zero hdens'⟩

end ApproxFDerivDef

end ApproxDef

/-! ### Section 4: Well-posedness, classical equivalences, locality, and Remark 5.5.2 -/

section HaarProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {μ : Measure E} [μ.IsAddHaarMeasure]

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private lemma eventually_pos_closedBall (x : E) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < μ (closedBall x r) :=
  eventually_nhdsWithin_of_forall fun _ hr => measure_closedBall_pos μ x hr

omit [BorelSpace E] in
private lemma eventually_lt_top_closedBall (x : E) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < ∞ :=
  eventually_nhdsWithin_of_forall fun _ _ => measure_closedBall_lt_top

/-- On a nontrivial finite-dimensional space with Haar measure, `closedBall` and `ball` define
the same density at `x`. -/
theorem hasDensity_iff_ball [Nontrivial E] (s : Set E) (x : E) (θ : ℝ≥0∞) :
    HasDensity μ s x θ ↔
      Tendsto (fun r : ℝ => μ (s ∩ ball x r) / μ (ball x r)) (𝓝[>] 0) (𝓝 θ) := by
  refine tendsto_congr' (eventually_nhdsWithin_of_forall fun r hr => ?_)
  have hsphere : μ (sphere x r) = 0 := Measure.addHaar_sphere μ x r
  have hball_eq : μ (ball x r) = μ (closedBall x r) := by
    rw [Measure.addHaar_ball_of_pos μ x hr, Measure.addHaar_closedBall μ x hr.le]
  have hinter : μ (s ∩ ball x r) = μ (s ∩ closedBall x r) := by
    apply le_antisymm
    · exact measure_mono (Set.inter_subset_inter_right s ball_subset_closedBall)
    · calc μ (s ∩ closedBall x r)
          ≤ μ ((s ∩ ball x r) ∪ sphere x r) := by
            refine measure_mono (fun y ⟨hys, hyc⟩ => ?_)
            rcases lt_or_eq_of_le (Metric.mem_closedBall.mp hyc) with hlt | heq
            · exact Or.inl ⟨hys, hlt⟩
            · exact Or.inr heq
        _ ≤ μ (s ∩ ball x r) + μ (sphere x r) := measure_union_le _ _
        _ = μ (s ∩ ball x r) := by rw [hsphere, add_zero]
  dsimp only
  rw [hball_eq, hinter]

omit [BorelSpace E] in
/-- **Well-posedness of the approximate limit** (p. 129): `f̃(x)` does not depend on the choice
of the auxiliary continuous function `g`. -/
theorem HasApproxLimitAt.unique {F : Type*} [TopologicalSpace F] [T2Space F]
    {f : E → F} {z₁ z₂ : F} {x : E}
    (h₁ : HasApproxLimitAt μ f z₁ x) (h₂ : HasApproxLimitAt μ f z₂ x) : z₁ = z₂ := by
  rcases h₁ with ⟨g₁, hg₁, hg₁x, hd₁⟩
  rcases h₂ with ⟨g₂, hg₂, hg₂x, hd₂⟩
  have hU : HasDensity μ ({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) x 0 :=
    hasDensity_zero_union hd₁ hd₂
  have hex : ∀ n : ℕ, ∃ y ∈ closedBall x (1 / ((n : ℝ) + 1)),
      y ∉ ({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) :=
    fun n => exists_notMem_closedBall_of_hasDensity_zero
      (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)
      hU (by positivity)
  choose y hyball hynot using hex
  have hy_tendsto : Tendsto y atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : dist (y n) x ≤ 1 / ((n : ℝ) + 1) := Metric.mem_closedBall.mp (hyball n)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  have heq : ∀ n, g₁ (y n) = g₂ (y n) := by
    intro n
    have h := hynot n
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at h
    exact h.1.symm.trans h.2
  have ht1 : Tendsto (fun n => g₁ (y n)) atTop (𝓝 z₁) :=
    hg₁x ▸ hg₁.tendsto.comp hy_tendsto
  have ht2 : Tendsto (fun n => g₂ (y n)) atTop (𝓝 z₂) :=
    hg₂x ▸ hg₂.tendsto.comp hy_tendsto
  rw [show (fun n => g₁ (y n)) = fun n => g₂ (y n) from funext heq] at ht1
  exact tendsto_nhds_unique ht1 ht2

omit [BorelSpace E] in
theorem HasApproxLimitAt.approxLimit_eq {F : Type*} [TopologicalSpace F] [T2Space F] [Zero F]
    {f : E → F} {z : F} {x : E} (hf : HasApproxLimitAt μ f z x) :
    approxLimit μ f x = z := by
  have hex : ApproxLimitAt μ f x := ⟨z, hf⟩
  simp only [approxLimit, hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).unique hf

/-- **Well-posedness of the approximate differential** (p. 129): `∇̃f(x)` does not depend on the
choice of the auxiliary differentiable function `g`. -/
theorem HasApproxFDerivAt.unique {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z₁ z₂ : F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h₁ : HasApproxFDerivAt μ f z₁ L₁ x) (h₂ : HasApproxFDerivAt μ f z₂ L₂ x) : L₁ = L₂ := by
  have hz : z₁ = z₂ := h₁.hasApproxLimitAt.unique h₂.hasApproxLimitAt
  subst hz
  rcases h₁ with ⟨g₁, hg₁, hg₁x, hd₁⟩
  rcases h₂ with ⟨g₂, hg₂, hg₂x, hd₂⟩
  have hU : HasDensity μ ({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) x 0 :=
    hasDensity_zero_union hd₁ hd₂
  by_contra hne
  have hdiff_ne : L₁ - L₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨v₀, hv₀⟩ : ∃ v₀ : E, (L₁ - L₂) v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hdiff_ne (ContinuousLinearMap.ext hall)
  have hv₀_ne : v₀ ≠ 0 := fun h0 => hv₀ (by simp [h0])
  let v : E := ‖v₀‖⁻¹ • v₀
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀_ne)]
  set δ : ℝ := ‖(L₁ - L₂) v‖
  have hδ_pos : 0 < δ := by
    dsimp [δ, v]
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne))]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₀_ne)) (norm_pos_iff.mpr hv₀)
  let η : ℝ := min (1 / 2) (δ / (4 * (‖L₁ - L₂‖ + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_L : ‖L₁ - L₂‖ * η ≤ δ / 4 := by
    have h1 : η ≤ δ / (4 * (‖L₁ - L₂‖ + 1)) := min_le_right _ _
    calc ‖L₁ - L₂‖ * η
        ≤ ‖L₁ - L₂‖ * (δ / (4 * (‖L₁ - L₂‖ + 1))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ ≤ (‖L₁ - L₂‖ + 1) * (δ / (4 * (‖L₁ - L₂‖ + 1))) := by
          gcongr; linarith
      _ = δ / 4 := by field_simp
  have hsub_fd : HasFDerivAt (fun y => g₁ y - g₂ y) (L₁ - L₂) x := hg₁.sub hg₂
  have hlo := hsub_fd.isLittleO
  have hε : 0 < δ / 8 := by positivity
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := Metric.eventually_nhds_iff.mp (hlo.bound hε)
  have hsub_ball : ∀ r : ℝ, 0 < r → 2 * r < r₀ →
      closedBall (x + r • v) (η * r) ⊆ ({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) ∩ closedBall x (2 * r) := by
    intro r hr h2r y hy
    have hydist_c : ‖y - (x + r • v)‖ ≤ η * r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hyx_eq : y - x = r • v + (y - (x + r • v)) := by abel
    have hyx_le : ‖y - x‖ ≤ 2 * r := by
      calc ‖y - x‖ = ‖r • v + (y - (x + r • v))‖ := by rw [hyx_eq]
        _ ≤ ‖r • v‖ + ‖y - (x + r • v)‖ := norm_add_le _ _
        _ ≤ r + η * r := by
            rw [norm_smul, Real.norm_of_nonneg hr.le, hv_norm, mul_one]
            exact add_le_add le_rfl hydist_c
        _ ≤ 2 * r := by nlinarith
    refine ⟨?_, ?_⟩
    · have hbd : ‖(g₁ y - g₂ y) - (g₁ x - g₂ x) - (L₁ - L₂) (y - x)‖ ≤ (δ / 8) * ‖y - x‖ := by
        have hlt : dist y x < r₀ := by
          rw [dist_eq_norm]
          exact hyx_le.trans_lt h2r
        simpa using hr₀ hlt
      rw [hg₁x, hg₂x, sub_self, sub_zero] at hbd
      have hlin_lb : (3 / 4) * δ * r ≤ ‖(L₁ - L₂) (y - x)‖ := by
        have h1 : (L₁ - L₂) (y - x) = r • (L₁ - L₂) v + (L₁ - L₂) (y - (x + r • v)) := by
          rw [hyx_eq, map_add, map_smul]
        have hnorm_rv : ‖r • (L₁ - L₂) v‖ = δ * r := by
          rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
        have hnorm_rem : ‖(L₁ - L₂) (y - (x + r • v))‖ ≤ (δ / 4) * r := by
          calc ‖(L₁ - L₂) (y - (x + r • v))‖
              ≤ ‖L₁ - L₂‖ * ‖y - (x + r • v)‖ := (L₁ - L₂).le_opNorm _
            _ ≤ ‖L₁ - L₂‖ * (η * r) := mul_le_mul_of_nonneg_left hydist_c (norm_nonneg _)
            _ = (‖L₁ - L₂‖ * η) * r := by ring
            _ ≤ (δ / 4) * r := mul_le_mul_of_nonneg_right hη_L hr.le
        have htri := norm_sub_norm_le (r • (L₁ - L₂) v) (-(L₁ - L₂) (y - (x + r • v)))
        rw [sub_neg_eq_add, norm_neg, ← h1, hnorm_rv] at htri
        linarith
      have hne_g : g₁ y ≠ g₂ y := by
        intro heq
        rw [heq, sub_self, zero_sub, norm_neg] at hbd
        nlinarith
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_ne_iff] at hnot
      exact hne_g (hnot.1.symm.trans hnot.2)
    · simpa [Metric.mem_closedBall, dist_eq_norm] using hyx_le
  let c : ℝ≥0∞ := ENNReal.ofReal (η / 2) ^ Module.finrank ℝ E
  have hc_pos : 0 < c := ENNReal.pow_pos (ENNReal.ofReal_pos.mpr (by positivity)) _
  have hlb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      c ≤ μ (({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) ∩ closedBall x t) / μ (closedBall x t) := by
    filter_upwards [Ioo_mem_nhdsGT hr₀_pos] with t ⟨ht0, htr₀⟩
    let r := t / 2
    have hr : 0 < r := half_pos ht0
    have h2r : 2 * r = t := by ring
    have hmono := measure_mono (μ := μ) (hsub_ball r hr (by linarith))
    rw [h2r] at hmono
    have hnum : μ (closedBall (x + r • v) (η * r)) =
        ENNReal.ofReal (η * r) ^ Module.finrank ℝ E * μ (ball 0 1) := by
      rw [Measure.addHaar_closedBall μ _ (mul_nonneg hη_pos.le hr.le),
        ENNReal.ofReal_pow (mul_nonneg hη_pos.le hr.le)]
    have hden : μ (closedBall x t) =
        ENNReal.ofReal t ^ Module.finrank ℝ E * μ (ball 0 1) := by
      rw [Measure.addHaar_closedBall μ _ ht0.le, ENNReal.ofReal_pow ht0.le]
    have hunit_pos : 0 < μ (ball (0 : E) 1) := measure_ball_pos μ 0 zero_lt_one
    have hunit_fin : μ (ball (0 : E) 1) ≠ ∞ := measure_ball_lt_top.ne
    have ht_pow_pos : ENNReal.ofReal t ^ Module.finrank ℝ E ≠ 0 :=
      (ENNReal.pow_pos (ENNReal.ofReal_pos.mpr ht0) _).ne'
    have ht_pow_fin : ENNReal.ofReal t ^ Module.finrank ℝ E ≠ ∞ :=
      ENNReal.pow_ne_top ENNReal.ofReal_ne_top
    have hratio : μ (closedBall (x + r • v) (η * r)) / μ (closedBall x t) = c := by
      rw [hnum, hden, ENNReal.mul_div_mul_right _ _ hunit_pos.ne' hunit_fin]
      have hfactor : ENNReal.ofReal (η * r) = ENNReal.ofReal (η / 2) * ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [r]
        ring
      rw [hfactor, mul_pow, ENNReal.mul_div_cancel_right ht_pow_pos ht_pow_fin]
    calc c = μ (closedBall (x + r • v) (η * r)) / μ (closedBall x t) := hratio.symm
      _ ≤ μ (({y | f y ≠ g₁ y} ∪ {y | f y ≠ g₂ y}) ∩ closedBall x t) / μ (closedBall x t) :=
          ENNReal.div_le_div_right hmono _
  have hle0 : c ≤ 0 := ge_of_tendsto hU hlb
  exact not_lt_of_ge hle0 hc_pos

theorem HasApproxFDerivAt.approxFDeriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : F} {L : E →L[ℝ] F} {x : E} (hf : HasApproxFDerivAt μ f z L x) :
    approxFDeriv μ f x = L := by
  have hex : ApproxDifferentiableAt μ f x := ⟨z, L, hf⟩
  simp only [approxFDeriv, hex, ↓reduceDIte]
  exact (Classical.choose_spec (Classical.choose_spec hex)).unique hf

/-- **Classical equivalence for approximate limits** (Definition 5.5.1, p. 129):
`f` has approximate limit `z` at `x` iff `{y | ε < dist (f y) z}` has density `0` at `x`
for every `ε > 0`. -/
theorem hasApproxLimitAt_iff_hasDensity_zero {F : Type*} [MetricSpace F]
    {f : E → F} {z : F} {x : E} :
    HasApproxLimitAt μ f z x ↔ ∀ ε : ℝ, 0 < ε → HasDensity μ {y | ε < dist (f y) z} x 0 := by
  constructor
  · rintro ⟨g, hg, hgx, hdens⟩ ε hε
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp
      (hg.tendsto.eventually (Metric.ball_mem_nhds (g x) hε))
    refine hasDensity_zero_mono (t := {y | f y ≠ g y} ∪ (ball x r₀)ᶜ) ?_ ?_
    · intro y hy
      change ε < dist (f y) z at hy
      by_cases hyb : y ∈ ball x r₀
      · left
        intro hfg
        have hlt : dist (g y) z < ε := by
          rw [← hgx]
          exact hball hyb
        rw [hfg] at hy
        exact not_lt_of_gt hy hlt
      · exact Or.inr hyb
    · refine hasDensity_zero_union hdens ?_
      rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
      · exact hasDensity_empty μ x
      · filter_upwards [Metric.ball_mem_nhds x hr₀] with y hy
        simp [hy]
  · intro hall
    let A : ℕ → Set E := fun k => {y | 1 / ((k : ℝ) + 1) < dist (f y) z}
    have hA : ∀ k, HasDensity μ (A k) x 0 := fun k => hall _ (by positivity)
    obtain ⟨r, hr_pos, hr_step, hU_dens⟩ := exists_radii_annulus_hasDensity_zero (μ := μ) (x := x) A hA
    have hr_anti : Antitone r := antitone_nat_of_succ_le (fun k => by linarith [hr_step k, hr_pos k])
    have hr_tendsto : Tendsto r atTop (𝓝 0) := by
      have hbound : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k * r 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc r (k + 1) ≤ r k / 2 := (hr_step k).le
            _ ≤ ((1 / 2 : ℝ) ^ k * r 0) / 2 := by linarith
            _ = (1 / 2 : ℝ) ^ (k + 1) * r 0 := by ring
      refine squeeze_zero (fun k => (hr_pos k).le) hbound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 0)
    set U : Set E := ⋃ k : ℕ, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))
    classical
    let g : E → F := fun y => if y ∈ U ∨ r 0 < dist y x ∨ y = x then z else f y
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine ⟨r k, hr_pos k, fun y hy => ?_⟩
      have hgx : g x = z := by simp [g]
      rw [hgx]
      by_cases hcond : y ∈ U ∨ r 0 < dist y x ∨ y = x
      · simp [g, hcond, hε]
      · push Not at hcond
        rcases hcond with ⟨hyU, hy_le_r0, hy_ne_x⟩
        have hdy_pos : 0 < dist y x := dist_pos.mpr hy_ne_x
        have hex : ∃ n : ℕ, r n < dist y x :=
          (hr_tendsto.eventually (Iio_mem_nhds hdy_pos)).exists
        let n₀ := Nat.find hex
        have hn₀_lt : r n₀ < dist y x := Nat.find_spec hex
        have hn₀_gt_k : k < n₀ := by
          by_contra hle; push Not at hle
          have : r k ≤ r n₀ := hr_anti hle
          linarith
        let m := n₀ - 1
        have hm_ge_k : k ≤ m := Nat.le_sub_one_of_lt hn₀_gt_k
        have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel (Nat.one_le_of_lt hn₀_gt_k)
        have hy_gt : y ∉ closedBall x (r (m + 1)) := by
          rw [Metric.mem_closedBall, not_le, hm_succ]
          exact hn₀_lt
        have hy_le : y ∈ closedBall x (r m) := by
          rw [Metric.mem_closedBall]
          by_contra hlt; push Not at hlt
          have : n₀ ≤ m := Nat.find_min' hex hlt
          omega
        have hy_not_Am : y ∉ A m := fun hyAm =>
          hyU (Set.mem_iUnion.mpr ⟨m, hyAm, hy_le, hy_gt⟩)
        have hdist_le : dist (f y) z ≤ 1 / ((m : ℝ) + 1) := not_lt.mp hy_not_Am
        have hmono_k : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_ge_k 1)
        have hgy : g y = f y := by simp [g, hyU, not_lt.mpr hy_le_r0, hy_ne_x]
        rw [hgy]
        linarith
    · simp [g]
    · have hsub : {y | f y ≠ g y} ⊆ U ∪ (closedBall x (r 0))ᶜ ∪ ({x} ∩ {y | f y ≠ z}) := by
        intro y hy
        by_cases hU : y ∈ U
        · exact Or.inl (Or.inl hU)
        · by_cases hgt : r 0 < dist y x
          · exact Or.inl (Or.inr (by rw [Set.mem_compl_iff, Metric.mem_closedBall]; linarith))
          · by_cases hx : y = x
            · refine Or.inr ⟨hx, ?_⟩
              simpa [g, hx] using hy
            · exfalso
              exact hy (by simp [g, hU, hgt, hx])
      refine hasDensity_zero_mono hsub (hasDensity_zero_union (hasDensity_zero_union hU_dens ?_) ?_)
      · rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
        · exact hasDensity_empty μ x
        · filter_upwards [Metric.ball_mem_nhds x (hr_pos 0)] with y hy
          simp [ball_subset_closedBall hy]
      · by_cases hnt : Nontrivial E
        · exact hasDensity_zero_of_measure_zero
            (measure_mono_null Set.inter_subset_left (measure_singleton x))
        · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
          have hfx : dist (f x) z = 0 := by
            by_contra hne
            have hpos : 0 < dist (f x) z := lt_of_le_of_ne dist_nonneg (Ne.symm hne)
            have hdens_x := hall (dist (f x) z / 2) (half_pos hpos)
            obtain ⟨y, _, hy⟩ := exists_notMem_closedBall_of_hasDensity_zero
              (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)
              hdens_x zero_lt_one
            rw [Subsingleton.elim y x] at hy
            exact hy (by change dist (f x) z / 2 < dist (f x) z; linarith)
          have hfx_eq : f x = z := dist_eq_zero.mp hfx
          have hempty : ({x} ∩ {y | f y ≠ z}) = ∅ := by
            ext y
            simp [hfx_eq]
          rw [hempty]
          exact hasDensity_empty μ x

/-- **Classical equivalence for approximate differentials** (Definition 5.5.1, p. 129):
`f` has approximate differential `L` with approximate limit `z` at `x` iff
`{y | ε * ‖y - x‖ < ‖f y - z - L (y - x)‖}` has density `0` at `x` for every `ε > 0`. -/
theorem hasApproxFDerivAt_iff_hasDensity_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : F} {L : E →L[ℝ] F} {x : E} :
    HasApproxFDerivAt μ f z L x ↔
      ∀ ε : ℝ, 0 < ε → HasDensity μ {y | ε * ‖y - x‖ < ‖f y - z - L (y - x)‖} x 0 := by
  constructor
  · rintro ⟨g, hg, hgx, hdens⟩ ε hε
    obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hg.isLittleO.bound hε)
    refine hasDensity_zero_mono (t := {y | f y ≠ g y} ∪ (ball x r₀)ᶜ) ?_ ?_
    · intro y hy
      change ε * ‖y - x‖ < ‖f y - z - L (y - x)‖ at hy
      by_cases hyb : y ∈ ball x r₀
      · left
        intro hfg
        have hbd : ‖g y - z - L (y - x)‖ ≤ ε * ‖y - x‖ := by
          simpa [hgx] using hball hyb
        rw [hfg] at hy
        exact not_lt_of_ge hbd hy
      · exact Or.inr hyb
    · refine hasDensity_zero_union hdens ?_
      rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
      · exact hasDensity_empty μ x
      · filter_upwards [Metric.ball_mem_nhds x hr₀] with y hy
        simp [hy]
  · intro hall
    let A : ℕ → Set E := fun k => {y | (1 / ((k : ℝ) + 1)) * ‖y - x‖ < ‖f y - z - L (y - x)‖}
    have hA : ∀ k, HasDensity μ (A k) x 0 := fun k => hall _ (by positivity)
    obtain ⟨r, hr_pos, hr_step, hU_dens⟩ := exists_radii_annulus_hasDensity_zero (μ := μ) (x := x) A hA
    have hr_anti : Antitone r := antitone_nat_of_succ_le (fun k => by linarith [hr_step k, hr_pos k])
    have hr_tendsto : Tendsto r atTop (𝓝 0) := by
      have hbound : ∀ k, r k ≤ (1 / 2 : ℝ) ^ k * r 0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          calc r (k + 1) ≤ r k / 2 := (hr_step k).le
            _ ≤ ((1 / 2 : ℝ) ^ k * r 0) / 2 := by linarith
            _ = (1 / 2 : ℝ) ^ (k + 1) * r 0 := by ring
      refine squeeze_zero (fun k => (hr_pos k).le) hbound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (r 0)
    set U : Set E := ⋃ k : ℕ, A k ∩ (closedBall x (r k) \ closedBall x (r (k + 1)))
    classical
    let g : E → F := fun y => if y ∈ U ∨ r 0 < dist y x ∨ y = x then z + L (y - x) else f y
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      refine Metric.eventually_nhds_iff.mpr ⟨r k, hr_pos k, fun y hy => ?_⟩
      have hgx : g x = z := by simp [g]
      rw [hgx]
      by_cases hcond : y ∈ U ∨ r 0 < dist y x ∨ y = x
      · have hgy : g y = z + L (y - x) := by simp [g, hcond]
        rw [hgy]
        have hzero : z + L (y - x) - z - L (y - x) = 0 := by abel
        rw [hzero, norm_zero]
        positivity
      · push Not at hcond
        rcases hcond with ⟨hyU, hy_le_r0, hy_ne_x⟩
        have hdy_pos : 0 < dist y x := dist_pos.mpr hy_ne_x
        have hex : ∃ n : ℕ, r n < dist y x :=
          (hr_tendsto.eventually (Iio_mem_nhds hdy_pos)).exists
        let n₀ := Nat.find hex
        have hn₀_lt : r n₀ < dist y x := Nat.find_spec hex
        have hn₀_gt_k : k < n₀ := by
          by_contra hle; push Not at hle
          have : r k ≤ r n₀ := hr_anti hle
          linarith
        let m := n₀ - 1
        have hm_ge_k : k ≤ m := Nat.le_sub_one_of_lt hn₀_gt_k
        have hm_succ : m + 1 = n₀ := Nat.sub_add_cancel (Nat.one_le_of_lt hn₀_gt_k)
        have hy_gt : y ∉ closedBall x (r (m + 1)) := by
          rw [Metric.mem_closedBall, not_le, hm_succ]
          exact hn₀_lt
        have hy_le : y ∈ closedBall x (r m) := by
          rw [Metric.mem_closedBall]
          by_contra hlt; push Not at hlt
          have : n₀ ≤ m := Nat.find_min' hex hlt
          omega
        have hy_not_Am : y ∉ A m := fun hyAm =>
          hyU (Set.mem_iUnion.mpr ⟨m, hyAm, hy_le, hy_gt⟩)
        have hbd_m : ‖f y - z - L (y - x)‖ ≤ (1 / ((m : ℝ) + 1)) * ‖y - x‖ := not_lt.mp hy_not_Am
        have hmono_k : 1 / ((m : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm_ge_k 1)
        have hgy : g y = f y := by simp [g, hyU, not_lt.mpr hy_le_r0, hy_ne_x]
        rw [hgy]
        calc ‖f y - z - L (y - x)‖ ≤ (1 / ((m : ℝ) + 1)) * ‖y - x‖ := hbd_m
          _ ≤ (1 / ((k : ℝ) + 1)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hmono_k (norm_nonneg _)
          _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)
    · simp [g]
    · have hsub : {y | f y ≠ g y} ⊆ U ∪ (closedBall x (r 0))ᶜ ∪ ({x} ∩ {y | f y ≠ z}) := by
        intro y hy
        by_cases hU : y ∈ U
        · exact Or.inl (Or.inl hU)
        · by_cases hgt : r 0 < dist y x
          · exact Or.inl (Or.inr (by rw [Set.mem_compl_iff, Metric.mem_closedBall]; linarith))
          · by_cases hx : y = x
            · refine Or.inr ⟨hx, ?_⟩
              simpa [g, hx] using hy
            · exfalso
              exact hy (by simp [g, hU, hgt, hx])
      refine hasDensity_zero_mono hsub (hasDensity_zero_union (hasDensity_zero_union hU_dens ?_) ?_)
      · rw [hasDensity_congr_of_eventuallyEq (t := ∅)]
        · exact hasDensity_empty μ x
        · filter_upwards [Metric.ball_mem_nhds x (hr_pos 0)] with y hy
          simp [ball_subset_closedBall hy]
      · by_cases hnt : Nontrivial E
        · exact hasDensity_zero_of_measure_zero
            (measure_mono_null Set.inter_subset_left (measure_singleton x))
        · have : Subsingleton E := not_nontrivial_iff_subsingleton.mp hnt
          have hfx : f x = z := by
            by_contra hne
            have hpos : 0 < ‖f x - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
            have hdens_x := hall 1 zero_lt_one
            obtain ⟨y, _, hy⟩ := exists_notMem_closedBall_of_hasDensity_zero
              (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)
              hdens_x zero_lt_one
            rw [Subsingleton.elim y x] at hy
            exact hy (by simpa using hpos)
          have hempty : ({x} ∩ {y | f y ≠ z}) = ∅ := by
            ext y
            simp [hfx]
          rw [hempty]
          exact hasDensity_empty μ x

/-- Classical division form of the approximate differential (p. 129 displayed formula):
on a nontrivial space, `HasApproxFDerivAt μ f z L x` iff
`{y | ε < ‖f y - z - L (y - x)‖ / ‖y - x‖}` has density `0` at `x` for every `ε > 0`. -/
theorem hasApproxFDerivAt_iff_hasDensity_zero_div [Nontrivial E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : F} {L : E →L[ℝ] F} {x : E} :
    HasApproxFDerivAt μ f z L x ↔
      ∀ ε : ℝ, 0 < ε → HasDensity μ {y | ε < ‖f y - z - L (y - x)‖ / ‖y - x‖} x 0 := by
  rw [hasApproxFDerivAt_iff_hasDensity_zero]
  refine forall₂_congr fun ε hε => ?_
  have hdiff : ∀ y : E, y ≠ x →
      (ε * ‖y - x‖ < ‖f y - z - L (y - x)‖ ↔ ε < ‖f y - z - L (y - x)‖ / ‖y - x‖) := by
    intro y hy
    exact (lt_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hy))).symm
  constructor
  · intro h
    refine hasDensity_zero_mono
      (t := {y | ε * ‖y - x‖ < ‖f y - z - L (y - x)‖} ∪ {x}) ?_
      (hasDensity_zero_union h (hasDensity_zero_of_measure_zero (measure_singleton x)))
    intro y hy
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl ((hdiff y hyx).mpr hy)
  · intro h
    refine hasDensity_zero_mono
      (t := {y | ε < ‖f y - z - L (y - x)‖ / ‖y - x‖} ∪ {x}) ?_
      (hasDensity_zero_union h (hasDensity_zero_of_measure_zero (measure_singleton x)))
    intro y hy
    by_cases hyx : y = x
    · exact Or.inr hyx
    · exact Or.inl ((hdiff y hyx).mp hy)

/-- **Lebesgue density theorem** (Remark 5.5.2, p. 129): every subset `B ⊆ E` has density `1`
at `μ`-a.e. point of `B`. -/
theorem ae_hasDensity_one {B : Set E} :
    ∀ᵐ x ∂μ.restrict B, HasDensity μ B x 1 := by
  have h := IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div μ B 1
  filter_upwards [h] with x hx
  exact hx (ι := ℝ) (l := 𝓝[>] (0 : ℝ)) (fun _ => x) id tendsto_id
    (eventually_nhdsWithin_of_forall fun r hr => by simp [Metric.mem_closedBall, hr.le])

/-- Equivalently, for a `μ`-null-measurable set `B`, `Bᶜ` has density `0` at `μ`-a.e. `x ∈ B`. -/
theorem ae_hasDensity_zero_compl {B : Set E} (hB : NullMeasurableSet B μ) :
    ∀ᵐ x ∂μ.restrict B, HasDensity μ Bᶜ x 0 := by
  filter_upwards [ae_hasDensity_one (μ := μ) (B := B)] with x hx
  exact (hasDensity_zero_compl_iff_one hB
    (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)).mpr hx

omit [BorelSpace E] in
/-- **Locality principle for approximate limits** (p. 129): at any point `x` where a measurable
coincidence set `B ∩ {y | f y = g y}` has density `1`, `f` and `g` have the same approximate
limits. -/
theorem hasApproxLimitAt_congr_of_hasDensity_one {F : Type*} [TopologicalSpace F]
    {f g : E → F} {B : Set E} {z : F} {x : E}
    (hmeas : NullMeasurableSet (B ∩ {y | f y = g y}) μ)
    (hdens : HasDensity μ (B ∩ {y | f y = g y}) x 1) :
    HasApproxLimitAt μ f z x ↔ HasApproxLimitAt μ g z x := by
  have hcompl : HasDensity μ (B ∩ {y | f y = g y})ᶜ x 0 :=
    (hasDensity_zero_compl_iff_one hmeas
      (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)).mpr hdens
  have hsub : {y | f y ≠ g y} ⊆ (B ∩ {y | f y = g y})ᶜ := fun y hy hmem => hy hmem.2
  have hfg : HasDensity μ {y | f y ≠ g y} x 0 := hasDensity_zero_mono hsub hcompl
  have hgf : HasDensity μ {y | g y ≠ f y} x 0 :=
    hasDensity_zero_mono (fun _ hy => Ne.symm hy) hfg
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hfg, fun hg => hg.congr_of_hasDensity_zero hgf⟩

omit [BorelSpace E] in
/-- **Locality principle for approximate differentials** (p. 129): at any point `x` where a
measurable coincidence set `B ∩ {y | f y = g y}` has density `1`, `f` and `g` have the same
approximate differentials. -/
theorem hasApproxFDerivAt_congr_of_hasDensity_one {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {B : Set E} {z : F} {L : E →L[ℝ] F} {x : E}
    (hmeas : NullMeasurableSet (B ∩ {y | f y = g y}) μ)
    (hdens : HasDensity μ (B ∩ {y | f y = g y}) x 1) :
    HasApproxFDerivAt μ f z L x ↔ HasApproxFDerivAt μ g z L x := by
  have hcompl : HasDensity μ (B ∩ {y | f y = g y})ᶜ x 0 :=
    (hasDensity_zero_compl_iff_one hmeas
      (eventually_pos_closedBall (μ := μ) x) (eventually_lt_top_closedBall (μ := μ) x)).mpr hdens
  have hsub : {y | f y ≠ g y} ⊆ (B ∩ {y | f y = g y})ᶜ := fun y hy hmem => hy hmem.2
  have hfg : HasDensity μ {y | f y ≠ g y} x 0 := hasDensity_zero_mono hsub hcompl
  have hgf : HasDensity μ {y | g y ≠ f y} x 0 :=
    hasDensity_zero_mono (fun _ hy => Ne.symm hy) hfg
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hfg, fun hg => hg.congr_of_hasDensity_zero hgf⟩

/-- **A.e. locality for approximate limits** (p. 129): if `f` and `g` agree on a measurable set
`B`, then for `μ`-a.e. `x ∈ B` they have the same approximate limits. -/
theorem ae_hasApproxLimitAt_congr_of_eqOn {F : Type*} [TopologicalSpace F]
    {f g : E → F} {B : Set E} (hB : NullMeasurableSet B μ) (heq : Set.EqOn f g B) :
    ∀ᵐ x ∂μ.restrict B, ∀ z : F, HasApproxLimitAt μ f z x ↔ HasApproxLimitAt μ g z x := by
  filter_upwards [ae_hasDensity_zero_compl (μ := μ) hB] with x hx z
  have hfg : HasDensity μ {y | f y ≠ g y} x 0 :=
    hasDensity_zero_mono (fun y hy hyB => hy (heq hyB)) hx
  have hgf : HasDensity μ {y | g y ≠ f y} x 0 :=
    hasDensity_zero_mono (fun _ hy => Ne.symm hy) hfg
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hfg, fun hg => hg.congr_of_hasDensity_zero hgf⟩

/-- **A.e. locality for approximate differentials** (p. 129): if `f` and `g` agree on a measurable
set `B`, then for `μ`-a.e. `x ∈ B` they have the same approximate differentials. -/
theorem ae_hasApproxFDerivAt_congr_of_eqOn {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {B : Set E} (hB : NullMeasurableSet B μ) (heq : Set.EqOn f g B) :
    ∀ᵐ x ∂μ.restrict B, ∀ (z : F) (L : E →L[ℝ] F),
      HasApproxFDerivAt μ f z L x ↔ HasApproxFDerivAt μ g z L x := by
  filter_upwards [ae_hasDensity_zero_compl (μ := μ) hB] with x hx z L
  have hfg : HasDensity μ {y | f y ≠ g y} x 0 :=
    hasDensity_zero_mono (fun y hy hyB => hy (heq hyB)) hx
  have hgf : HasDensity μ {y | g y ≠ f y} x 0 :=
    hasDensity_zero_mono (fun _ hy => Ne.symm hy) hfg
  exact ⟨fun hf => hf.congr_of_hasDensity_zero hfg, fun hg => hg.congr_of_hasDensity_zero hgf⟩

/-- **Remark 5.5.2** (p. 129): every `μ`-a.e. measurable function `f : E → F` into a separable
metric space has an approximate limit at `μ`-a.e. `x`, equal to `f x` `μ`-a.e. -/
theorem ae_hasApproxLimitAt_of_aemeasurable {F : Type*} [MetricSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {f : E → F} (hf : AEMeasurable f μ) :
    ∀ᵐ x ∂μ, HasApproxLimitAt μ f (f x) x := by
  by_cases hne : Nonempty F
  · obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense F
    let idx : Set (F × ℚ) := {p | p.1 ∈ D ∧ (0 : ℚ) < p.2}
    have hidx_count : idx.Countable :=
      (hD_count.prod (Set.countable_univ (α := ℚ))).mono
        (fun p hp => Set.mem_prod.mpr ⟨hp.1, Set.mem_univ _⟩)
    have hbad : ∀ p ∈ idx, ∀ᵐ x ∂μ,
        f x ∈ ball p.1 (p.2 : ℝ) → HasDensity μ (f ⁻¹' ball p.1 (p.2 : ℝ))ᶜ x 0 := by
      intro p _
      have hmeas : NullMeasurableSet (f ⁻¹' ball p.1 (p.2 : ℝ)) μ :=
        hf.nullMeasurable Metric.isOpen_ball.measurableSet
      have h := ae_hasDensity_zero_compl (μ := μ) hmeas
      rwa [ae_restrict_iff'₀ hmeas] at h
    have hall : ∀ᵐ x ∂μ, ∀ p ∈ idx,
        f x ∈ ball p.1 (p.2 : ℝ) → HasDensity μ (f ⁻¹' ball p.1 (p.2 : ℝ))ᶜ x 0 :=
      (ae_ball_iff hidx_count).mpr hbad
    filter_upwards [hall] with x hx
    rw [hasApproxLimitAt_iff_hasDensity_zero]
    intro ε hε
    obtain ⟨q, hq_pos, hq_lt⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    have hq_pos' : (0 : ℚ) < q := by exact_mod_cast hq_pos
    obtain ⟨c, hcD, hcx⟩ := Metric.mem_closure_iff.mp (hD_dense (f x)) (q : ℝ) hq_pos
    have hmem_ball : f x ∈ ball c (q : ℝ) := by
      rw [Metric.mem_ball]
      exact hcx
    have hdens_c : HasDensity μ (f ⁻¹' ball c (q : ℝ))ᶜ x 0 :=
      hx (c, q) ⟨hcD, hq_pos'⟩ hmem_ball
    refine hasDensity_zero_mono ?_ hdens_c
    intro y hy hfy
    rw [Set.mem_preimage, Metric.mem_ball] at hfy
    have hdist : dist (f y) (f x) < ε := by
      calc dist (f y) (f x) ≤ dist (f y) c + dist c (f x) := dist_triangle _ _ _
        _ = dist (f y) c + dist (f x) c := by rw [dist_comm c (f x)]
        _ < (q : ℝ) + (q : ℝ) := add_lt_add hfy hcx
        _ < ε := by linarith
    exact not_lt_of_gt hy hdist
  · exact Eventually.of_forall fun x => absurd ⟨f x⟩ hne

/-- Corollary of Remark 5.5.2: for an `AEMeasurable` function `f`, `approxLimit μ f =ᵐ[μ] f`. -/
theorem approxLimit_ae_eq_of_aemeasurable {F : Type*} [MetricSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F] [Zero F]
    {f : E → F} (hf : AEMeasurable f μ) :
    approxLimit μ f =ᵐ[μ] f := by
  filter_upwards [ae_hasApproxLimitAt_of_aemeasurable hf] with x hx
  exact hx.approxLimit_eq

end HaarProperties

end GradientFlows
