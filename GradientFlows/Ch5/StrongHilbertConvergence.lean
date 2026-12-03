module

public import GradientFlows.Ch5.WeakHilbertConvergence
public import GradientFlows.Ch5.NarrowTests
import Mathlib.Tactic

/-!
# Strong narrow convergence from weak narrow convergence and moment convergence

Formalisation of Theorem 5.1.13 (pp. 115–117, equations `(5.1.37)`–`(5.1.43)`) of
Ambrosio, Gigli and Savaré, *Gradient Flows in Metric Spaces and in the Space of Probability
Measures*, second edition (2008). Written by antigravity.

## Main results

* `unifIntegrableWRT_of_limsup_le_lsc`: a strengthening of `(5.1.24)` to nonnegative lower
  semicontinuous functions `g : Y → [0, ∞]` (using `g ≤ 2 (g - min g k)` on `{g ≥ 2 k}`),
  yielding uniform integrability of `x ↦ j ‖x‖` on `WeakNormSpace d`.
* `WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_j`: **Theorem 5.1.13** — if
  `j : [0, ∞) → [0, ∞)` is continuous, strictly increasing, and surjective, `μ_n → μ` narrowly
  in `P(X_ϖ)`, and `∫ j(‖x‖) dμ_n → ∫ j(‖x‖) dμ < ∞`, then `μ_n → μ` narrowly in `P(X)`.
* `WeakNormData.tendsto_of_tendsto_weakNormProb_of_tendsto_moment`: the `p`-moment corollary
  (`j(r) = r ^ p` for `p > 0`).
-/

@[expose] public section

namespace GradientFlows

open MeasureTheory Set Filter Topology Metric BoundedContinuousFunction TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Section 1: Uniform integrability of l.s.c. functions with converging integrals -/

section LSCUnifIntegrable

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
variable [OpensMeasurableSpace Y] [HasOuterApproxClosed Y]

/-- If `μ_n → μ` narrowly and `g : Y → [0, ∞]` is lower semicontinuous with finite integrals
and `limsup ∫⁻ g dμ_n ≤ ∫⁻ g dμ < ∞`, then `g` is uniformly integrable w.r.t. `{μ_n}`.
Unlike `(5.1.24)`, this does not require `{g ≥ k}` to be closed. -/
theorem unifIntegrableWRT_of_limsup_le_lsc {μ : ProbabilityMeasure Y}
    {μs : ℕ → ProbabilityMeasure Y} (hμ : Tendsto μs atTop (𝓝 μ))
    {g : Y → ℝ≥0∞} (hg : LowerSemicontinuous g)
    (hfin : ∀ n, ∫⁻ y, g y ∂(μs n : Measure Y) < ∞)
    (hlim : atTop.limsup (fun n => ∫⁻ y, g y ∂(μs n : Measure Y)) ≤
      ∫⁻ y, g y ∂(μ : Measure Y))
    (hμfin : ∫⁻ y, g y ∂(μ : Measure Y) < ∞) :
    UnifIntegrableWRT g (Set.range fun n => (μs n : Measure Y)) := by
  have hgm : Measurable g := hg.measurable
  intro ε hε
  -- Pointwise identity for any `k : ℝ≥0` and `ν`:
  -- `∫⁻_{2k ≤ g} g dν + 2 ∫⁻ min(g, k) dν ≤ 2 ∫⁻ g dν`.
  have hkey : ∀ (k : ℝ≥0) (ν : Measure Y),
      ∫⁻ y in {y | ((2 * k : ℝ≥0) : ℝ≥0∞) ≤ g y}, g y ∂ν +
        2 * ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂ν ≤
      2 * ∫⁻ y, g y ∂ν := by
    intro k ν
    have hS : MeasurableSet {y | ((2 * k : ℝ≥0) : ℝ≥0∞) ≤ g y} :=
      measurableSet_le measurable_const hgm
    rw [← lintegral_indicator hS, ← lintegral_const_mul _ (hgm.min measurable_const),
      ← lintegral_add_left (hgm.indicator hS), ← lintegral_const_mul _ hgm]
    refine lintegral_mono (fun y => ?_)
    by_cases hy : ((2 * k : ℝ≥0) : ℝ≥0∞) ≤ g y
    · rw [Set.indicator_of_mem (show y ∈ {y | ((2 * k : ℝ≥0) : ℝ≥0∞) ≤ g y} from hy)]
      have hk_le : (k : ℝ≥0∞) ≤ g y := by
        have h1 : (k : ℝ≥0∞) ≤ ((2 * k : ℝ≥0) : ℝ≥0∞) := by
          push_cast
          calc (k : ℝ≥0∞) = 1 * k := (one_mul _).symm
            _ ≤ 2 * k := by gcongr; norm_num
        exact h1.trans hy
      rw [min_eq_right hk_le]
      have h2k : (2 : ℝ≥0∞) * (k : ℝ≥0∞) ≤ g y := by simpa using hy
      calc g y + 2 * (k : ℝ≥0∞) ≤ g y + g y := add_le_add le_rfl h2k
        _ = 2 * g y := (two_mul (g y)).symm
    · rw [Set.indicator_of_notMem (show y ∉ {y | ((2 * k : ℝ≥0) : ℝ≥0∞) ≤ g y} from hy), zero_add]
      exact mul_le_mul_right (min_le_left _ _) 2
  -- Choose `k : ℝ≥0` so that `∫⁻ g dμ ≤ ∫⁻ min(g, k) dμ + ε / 6`.
  have hε6_pos : (0 : ℝ≥0∞) < min (ε / 6) 1 :=
    lt_min (ENNReal.div_pos hε.ne' (by simp)) one_pos
  set η : ℝ≥0∞ := min (ε / 6) 1 with hη_def
  have hη_top : η ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hη_le : 6 * η ≤ ε := by
    calc 6 * η ≤ 6 * (ε / 6) := mul_le_mul_right (min_le_left _ _) 6
      _ = ε := ENNReal.mul_div_cancel (by norm_num) (by simp)
  have hsup : ⨆ k : ℕ, ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y) =
      ∫⁻ y, g y ∂(μ : Measure Y) := by
    rw [← lintegral_iSup (fun k => hgm.min measurable_const)
      (fun a b hab y => min_le_min_left _ (by exact_mod_cast hab))]
    refine lintegral_congr (fun y => ?_)
    show ⨆ k : ℕ, g y ⊓ (k : ℝ≥0∞) = g y
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have hex_k : ∃ k : ℕ, ∫⁻ y, g y ∂(μ : Measure Y) ≤
      ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y) + η := by
    rcases eq_or_ne (∫⁻ y, g y ∂(μ : Measure Y)) 0 with h0 | h0
    · exact ⟨0, by rw [h0]; exact bot_le⟩
    · have hlt : ∫⁻ y, g y ∂(μ : Measure Y) - η <
          ⨆ k : ℕ, ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y) := by
        rw [hsup]
        exact ENNReal.sub_lt_self hμfin.ne h0 hε6_pos.ne'
      obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
      exact ⟨k, (AddLECancellable.lt_add_of_tsub_lt_right (ENNReal.cancel_of_ne hη_top) hk).le⟩
  obtain ⟨k, hk_mu⟩ := hex_k
  -- Eventual bounds on `∫⁻ g dμ_n` and `∫⁻ min(g, k) dμ_n`.
  have e1 : ∀ᶠ n in atTop, ∫⁻ y, g y ∂(μs n : Measure Y) <
      ∫⁻ y, g y ∂(μ : Measure Y) + η :=
    eventually_lt_of_limsup_lt (lt_of_le_of_lt hlim (ENNReal.lt_add_right hμfin.ne hε6_pos.ne'))
  have hmin_lsc : LowerSemicontinuous (fun y => min (g y) (k : ℝ≥0∞)) :=
    hg.inf lowerSemicontinuous_const
  have e2 : ∀ᶠ n in atTop, ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y) <
      ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μs n : Measure Y) + η := by
    set a := ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y)
    have ha : a ≠ ∞ := ne_top_of_le_ne_top hμfin.ne (lintegral_mono fun _ => min_le_left _ _)
    rcases eq_or_ne a 0 with h0 | h0
    · exact Eventually.of_forall fun _ => by rw [h0]; exact lt_of_lt_of_le hε6_pos le_add_self
    · have := eventually_lt_of_lt_liminf (lt_of_lt_of_le (ENNReal.sub_lt_self ha h0 hε6_pos.ne')
        (lintegral_le_liminf_of_lowerSemicontinuous hμ hmin_lsc))
      filter_upwards [this] with n hn
      exact AddLECancellable.lt_add_of_tsub_lt_right (ENNReal.cancel_of_ne hη_top) hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 (e1.and e2)
  have htail : ∀ n ≥ N,
      ∫⁻ y in {y | ((2 * (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ g y}, g y ∂(μs n : Measure Y) ≤ ε := by
    intro n hn
    obtain ⟨h1, h2⟩ := hN n hn
    set Mn := ∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μs n : Measure Y)
    have hMn : 2 * Mn ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_le_ne_top (hfin n).ne (lintegral_mono fun _ => min_le_left _ _))
    have hstep : ∫⁻ y in {y | ((2 * (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ g y}, g y ∂(μs n : Measure Y) +
        2 * Mn ≤ 6 * η + 2 * Mn := by
      calc ∫⁻ y in {y | ((2 * (k : ℝ≥0) : ℝ≥0) : ℝ≥0∞) ≤ g y}, g y ∂(μs n : Measure Y) + 2 * Mn
          ≤ 2 * ∫⁻ y, g y ∂(μs n : Measure Y) := by simpa using hkey (k : ℝ≥0) (μs n : Measure Y)
        _ ≤ 2 * (∫⁻ y, g y ∂(μ : Measure Y) + η) := mul_le_mul_right h1.le 2
        _ ≤ 2 * ((∫⁻ y, min (g y) (k : ℝ≥0∞) ∂(μ : Measure Y) + η) + η) := by gcongr
        _ ≤ 2 * (((Mn + η) + η) + η) := by gcongr
        _ = 6 * η + 2 * Mn := by ring
    exact ((ENNReal.add_le_add_iff_right hMn).mp hstep).trans hη_le
  -- Cover the first `N` measures.
  have hhead : ∀ n, ∃ kn : ℝ≥0, ∫⁻ y in {y | (kn : ℝ≥0∞) ≤ g y}, g y ∂(μs n : Measure Y) ≤ ε :=
    fun n => exists_setLIntegral_le_of_lintegral_lt_top hgm (hfin n) hε
  choose kn hkn using hhead
  refine ⟨(2 * (k : ℝ≥0)) ⊔ (Finset.range N).sup kn, ?_⟩
  rintro _ ⟨n, rfl⟩
  rcases lt_or_ge n N with hn | hn
  · refine (setLIntegral_le_of_le ?_).trans (hkn n)
    exact le_sup_of_le_right (Finset.le_sup (Finset.mem_range.2 hn))
  · exact (setLIntegral_le_of_le le_sup_left).trans (htail n hn)

end LSCUnifIntegrable

/-! ### Section 2: Uniform Lipschitz approximation of bounded monotone uniformly continuous maps -/

section MonotoneApprox

/-- Inf-convolution on `ℝ` of a bounded monotone uniformly continuous function `θ : ℝ → ℝ`
is bounded, monotone, `k`-Lipschitz, and converges uniformly to `θ` as `k → ∞`. -/
private theorem exists_lipschitz_monotone_approx {θ : ℝ → ℝ}
    (hmono : Monotone θ) (huc : UniformContinuous θ) (hbd : ∃ M : ℝ, ∀ t, |θ t| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : ℝ≥0) (ψ : ℝ → ℝ),
      0 < K ∧ LipschitzWith K ψ ∧ Monotone ψ ∧ (∃ M' : ℝ, ∀ t, |ψ t| ≤ M') ∧
      ∀ t : ℝ, |ψ t - θ t| ≤ ε := by
  obtain ⟨M₀, hM₀⟩ := hbd
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right _ _
  have hθ_bd : ∀ t, |θ t| ≤ M := fun t => (hM₀ t).trans (le_max_left _ _)
  have hθ_lb : ∀ t, -M ≤ θ t := fun t => neg_le_of_abs_le (hθ_bd t)
  have hθ_ub : ∀ t, θ t ≤ M := fun t => le_of_abs_le (hθ_bd t)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  let K : ℝ≥0 := ((2 * M + 1) / δ + 1).toNNReal
  have hK_pos : (0 : ℝ≥0) < K := Real.toNNReal_pos.mpr (by positivity)
  have hK_ge : (2 * M + 1) / δ ≤ (K : ℝ) := by
    have hpos : (0 : ℝ) ≤ (2 * M + 1) / δ + 1 := by positivity
    rw [Real.coe_toNNReal _ hpos]
    linarith
  let ψ : ℝ → ℝ := infConv θ (K : ℝ)
  have hψ_lip : LipschitzWith K ψ := lipschitzWith_infConv hθ_lb K
  have hψ_le : ∀ t, ψ t ≤ θ t := fun t => infConv_le hθ_lb K.2 t
  have hψ_lb : ∀ t, -M ≤ ψ t := fun t => le_infConv hθ_lb K.2 t
  have hψ_mono : Monotone ψ := by
    intro t₁ t₂ hle
    refine le_ciInf (fun s => ?_)
    have hshift : ψ t₁ ≤ θ (s - (t₂ - t₁)) + (K : ℝ) * dist t₁ (s - (t₂ - t₁)) :=
      ciInf_le (bddBelow_range_infConv hθ_lb K.2 t₁) (s - (t₂ - t₁))
    have hdist : dist t₁ (s - (t₂ - t₁)) = dist t₂ s := by
      simp [Real.dist_eq]
    have hθ_le : θ (s - (t₂ - t₁)) ≤ θ s := hmono (by linarith)
    rw [hdist] at hshift
    linarith
  have hψ_approx : ∀ t, |ψ t - θ t| ≤ ε := by
    intro t
    have h1 : ψ t ≤ θ t := hψ_le t
    have h2 : θ t - ε ≤ ψ t := by
      refine le_ciInf (fun s => ?_)
      by_cases hlt : dist t s < δ
      · have hdiff := hδ hlt
        rw [Real.dist_eq] at hdiff
        have h3 : θ t - ε ≤ θ s := by linarith [abs_sub_le_iff.mp hdiff.le]
        have h4 : 0 ≤ (K : ℝ) * dist t s := mul_nonneg K.2 dist_nonneg
        linarith
      · push Not at hlt
        have h4 : 2 * M + 1 ≤ (K : ℝ) * dist t s := by
          calc 2 * M + 1 = ((2 * M + 1) / δ) * δ := by field_simp
            _ ≤ (K : ℝ) * δ := mul_le_mul_of_nonneg_right hK_ge hδ_pos.le
            _ ≤ (K : ℝ) * dist t s := mul_le_mul_of_nonneg_left hlt K.2
        linarith [hθ_lb s, hθ_ub t]
    rw [abs_le]
    constructor <;> linarith
  refine ⟨K, ψ, hK_pos, hψ_lip, hψ_mono, ⟨M, fun t => ?_⟩, hψ_approx⟩
  rw [abs_le]
  exact ⟨hψ_lb t, (hψ_le t).trans (hθ_ub t)⟩

end MonotoneApprox

/-! ### Section 3: Theorem 5.1.13 -/

section Theorem5113

variable {ι : Type*} {X : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] [SeparableSpace X]
variable [MeasurableSpace X] [BorelSpace X]

namespace WeakNormData

variable (d : WeakNormData ι X)
variable [MeasurableSpace (WeakNormSpace d)] [BorelSpace (WeakNormSpace d)]

omit [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Strong norm `x ↦ ‖x‖` is weakly lower semicontinuous on any real Hilbert space. -/
private theorem lowerSemicontinuous_norm_weakSpace :
    LowerSemicontinuous (fun z : WeakSpace ℝ X => ‖(toWeakSpace ℝ X).symm z‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {z : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm z‖ ≤ c}
  have heq : {z : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm z‖ ≤ c} =
      toWeakSpace ℝ X '' Metric.closedBall (0 : X) c := by
    ext z
    constructor
    · intro hz
      exact ⟨(toWeakSpace ℝ X).symm z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz,
        by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
  rw [heq]
  exact isClosed_closedBall_weakSpace (0 : X) c

omit [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] in
/-- Translated norm `x ↦ ‖x - y‖` is weakly lower semicontinuous on any real Hilbert space. -/
private theorem lowerSemicontinuous_norm_sub_weakSpace (y : X) :
    LowerSemicontinuous (fun z : WeakSpace ℝ X => ‖(toWeakSpace ℝ X).symm z - y‖) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  change IsClosed {z : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm z - y‖ ≤ c}
  have heq : {z : WeakSpace ℝ X | ‖(toWeakSpace ℝ X).symm z - y‖ ≤ c} =
      toWeakSpace ℝ X '' Metric.closedBall y c := by
    ext z
    constructor
    · intro hz
      exact ⟨(toWeakSpace ℝ X).symm z, by simpa [Metric.mem_closedBall, dist_eq_norm] using hz,
        by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa [Metric.mem_closedBall, dist_eq_norm] using hx
  rw [heq]
  exact isClosed_closedBall_weakSpace y c

/-- **Theorem 5.1.13** (pp. 115–117): let `j : [0, ∞) → [0, ∞)` be continuous, strictly
increasing, and surjective. If `μ_n → μ` narrowly in `P(X_ϖ)` and
`∫ j(‖x‖) dμ_n → ∫ j(‖x‖) dμ < ∞`, then `μ_n → μ` narrowly in `P(X)` (strong topology). -/
theorem tendsto_of_tendsto_weakNormProb_of_tendsto_j
    {j : ℝ → ℝ}
    (hj_cont : ContinuousOn j (Set.Ici 0))
    (hj_mono : StrictMonoOn j (Set.Ici 0))
    (hj_maps : Set.MapsTo j (Set.Ici 0) (Set.Ici 0))
    (hj_surj : Set.SurjOn j (Set.Ici 0) (Set.Ici 0))
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hint : Integrable (fun x => j ‖x‖) (μ : Measure X))
    (hint_n : ∀ n, Integrable (fun x => j ‖x‖) (μs n : Measure X))
    (hlim : Tendsto (fun n => ∫ x, j ‖x‖ ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, j ‖x‖ ∂(μ : Measure X)))) :
    Tendsto μs atTop (𝓝 μ) := by
  -- Step 0: basic properties of `j` and `J(x) = j ‖x‖`.
  have hj_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ j r := fun r hr => hj_maps hr
  have hj_coerc : Tendsto j atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    obtain ⟨r, hr0, hrb⟩ := hj_surj (show max b 0 ∈ Set.Ici (0 : ℝ) from le_max_right _ _)
    refine ⟨r, fun s hs => ?_⟩
    have hs0 : 0 ≤ s := hr0.trans hs
    have hle : j r ≤ j s := hj_mono.monotoneOn hr0 hs0 hs
    linarith [le_max_left b 0]
  have hj_norm_cont : Continuous (fun x : X => j ‖x‖) :=
    hj_cont.comp_continuous continuous_norm (fun _ => norm_nonneg _)
  have hj_weak_lsc : LowerSemicontinuous (fun z : WeakSpace ℝ X => j ‖(toWeakSpace ℝ X).symm z‖) := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    change IsClosed {z : WeakSpace ℝ X | j ‖(toWeakSpace ℝ X).symm z‖ ≤ c}
    by_cases hc : c < j 0
    · have hempty : {z : WeakSpace ℝ X | j ‖(toWeakSpace ℝ X).symm z‖ ≤ c} = ∅ := by
        ext z
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        exact hc.trans_le (hj_mono.monotoneOn le_rfl (norm_nonneg _) (norm_nonneg _))
      rw [hempty]
      exact isClosed_empty
    · push Not at hc
      have hc0 : 0 ≤ c := (hj_nonneg 0 le_rfl).trans hc
      obtain ⟨R, hR0, hRc⟩ := hj_surj hc0
      have heq : {z : WeakSpace ℝ X | j ‖(toWeakSpace ℝ X).symm z‖ ≤ c} =
          toWeakSpace ℝ X '' Metric.closedBall (0 : X) R := by
        ext z
        constructor
        · intro hz
          have hz' : j ‖(toWeakSpace ℝ X).symm z‖ ≤ c := hz
          refine ⟨(toWeakSpace ℝ X).symm z, ?_, by simp⟩
          rw [Metric.mem_closedBall, dist_zero_right]
          by_contra hgt; push Not at hgt
          have hlt := hj_mono hR0 (norm_nonneg _) hgt
          linarith
        · rintro ⟨x, hx, rfl⟩
          rw [Metric.mem_closedBall, dist_zero_right] at hx
          have hle := hj_mono.monotoneOn (norm_nonneg _) hR0 hx
          simpa [hRc] using hle
      rw [heq]
      exact isClosed_closedBall_weakSpace (0 : X) R
  have hj_coerc_ereal : Tendsto (fun x : X => (j ‖x‖ : EReal)) (Filter.comap norm atTop) (𝓝 ⊤) := by
    have h1 : Tendsto (fun r : ℝ => (j r : EReal)) atTop (𝓝 ⊤) :=
      EReal.tendsto_coe_atTop.comp hj_coerc
    exact h1.comp tendsto_comap
  have hj_weakNorm_lsc : LowerSemicontinuous (fun w : WeakNormSpace d => (j ‖w.val‖ : EReal)) :=
    d.lowerSemicontinuous_weakNorm_of_coercive
      (continuous_coe_real_ereal.comp_lowerSemicontinuous hj_weak_lsc
        (fun _ _ h => EReal.coe_le_coe_iff.mpr h))
      hj_coerc_ereal
  -- Step 1: weak tightness `(5.1.32)` and uniform integrability of `j ‖x‖`.
  obtain ⟨C₀, hC₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).mp
    (hlim.isBoundedUnder_le |> fun _ => hlim.isCompact_insert_range.isBounded)
  have hJ_int_le : ∀ n, ∫ x, j ‖x‖ ∂(μs n : Measure X) ≤ max C₀ 0 := fun n => by
    have hmem := hC₀ (Set.mem_insert_of_mem _ ⟨n, rfl⟩)
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hmem
    exact (le_abs_self _).trans (hmem.trans (le_max_left _ _))
  have hWT : IsWeaklyTight (Set.range fun n => (μs n : Measure X)) := by
    rw [isWeaklyTight_iff_exists_lintegral_le]
    refine ⟨fun x => ENNReal.ofReal (j ‖x‖),
      ENNReal.continuous_ofReal.measurable.comp hj_norm_cont.measurable, ?_,
      ENNReal.ofReal (max C₀ 0), ENNReal.ofReal_lt_top, ?_⟩
    · exact (ENNReal.tendsto_ofReal_atTop.comp hj_coerc).comp tendsto_comap
    · rintro _ ⟨n, rfl⟩
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_n n)
        (Eventually.of_forall fun x => hj_nonneg _ (norm_nonneg x))]
      exact ENNReal.ofReal_le_ofReal (hJ_int_le n)
  -- Uniform integrability of `x ↦ ENNReal.ofReal (j ‖x‖)` via `unifIntegrableWRT_of_limsup_le_lsc`.
  have hJ_UI : UnifIntegrableWRT (fun x => ENNReal.ofReal (j ‖x‖))
      (Set.range fun n => (μs n : Measure X)) := by
    have hJw_lsc : LowerSemicontinuous (fun w : WeakNormSpace d => ENNReal.ofReal (j ‖w.val‖)) := by
      simpa only [EReal.real_coe_toENNReal] using lowerSemicontinuous_posPart hj_weakNorm_lsc
    have hconv : ∀ ν : ProbabilityMeasure X, Integrable (fun x => j ‖x‖) (ν : Measure X) →
        ∫⁻ w, ENNReal.ofReal (j ‖w.val‖) ∂(d.toWeakNormProb ν : Measure (WeakNormSpace d)) =
          ENNReal.ofReal (∫ x, j ‖x‖ ∂(ν : Measure X)) := by
      intro ν hν
      rw [d.lintegral_toWeakNormProb ν (f := fun x => ENNReal.ofReal (j ‖x‖))
          (ENNReal.continuous_ofReal.measurable.comp hj_norm_cont.measurable),
        ← ofReal_integral_eq_lintegral_ofReal hν
          (Eventually.of_forall fun x => hj_nonneg _ (norm_nonneg x))]
    have hUI_w := unifIntegrableWRT_of_limsup_le_lsc hμ hJw_lsc
      (fun n => by rw [hconv _ (hint_n n)]; exact ENNReal.ofReal_lt_top)
      (by
        simp_rw [hconv _ (hint_n _), hconv _ hint]
        exact (ENNReal.tendsto_ofReal hlim).limsup_eq.le)
      (by rw [hconv _ hint]; exact ENNReal.ofReal_lt_top)
    intro ε hε
    obtain ⟨k, hk⟩ := hUI_w ε hε
    refine ⟨k, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hS : MeasurableSet {x : X | (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖x‖)} :=
      measurableSet_le measurable_const (ENNReal.continuous_ofReal.measurable.comp hj_norm_cont.measurable)
    have hSw : MeasurableSet {w : WeakNormSpace d | (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖w.val‖)} :=
      measurableSet_le measurable_const hJw_lsc.measurable
    rw [← lintegral_indicator hS]
    have heq_int := d.lintegral_toWeakNormProb (μs n)
      (f := {x : X | (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖x‖)}.indicator (fun x => ENNReal.ofReal (j ‖x‖)))
      ((ENNReal.continuous_ofReal.measurable.comp hj_norm_cont.measurable).indicator hS)
    rw [← heq_int]
    have hfun : (fun w : WeakNormSpace d =>
        ({x : X | (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖x‖)}.indicator
          (fun x => ENNReal.ofReal (j ‖x‖))) w.val) =
        {w : WeakNormSpace d | (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖w.val‖)}.indicator
          (fun w => ENNReal.ofReal (j ‖w.val‖)) := by
      ext w
      by_cases hw : (k : ℝ≥0∞) ≤ ENNReal.ofReal (j ‖w.val‖) <;> simp [hw]
    rw [hfun, lintegral_indicator hSw]
    exact hk _ ⟨n, rfl⟩
  -- Step 2: growth condition `(5.1.38)` implies uniform integrability and integrability.
  let HasJGrowth (h : X → ℝ) : Prop :=
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : X, |h x| ≤ A + B * j ‖x‖
  have hUI_of_growth : ∀ {h : X → ℝ}, HasJGrowth h →
      UnifIntegrableWRT (fun x => ‖h x‖ₑ) (Set.range fun n => (μs n : Measure X)) := by
    rintro h ⟨A, B, hA, hB, hAB⟩
    refine (hJ_UI.const_add_mul
      (ENNReal.continuous_ofReal.measurable.comp hj_norm_cont.measurable)
      A.toNNReal B.toNNReal).mono_fun (fun x => ?_)
    rw [Real.enorm_eq_ofReal_abs]
    show ENNReal.ofReal |h x| ≤
      ENNReal.ofReal A + ENNReal.ofReal B * ENNReal.ofReal (j ‖x‖)
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_add hA (mul_nonneg hB (hj_nonneg _ (norm_nonneg x)))]
    exact ENNReal.ofReal_le_ofReal (hAB x)
  have hint_of_growth : ∀ {h : X → ℝ}, Continuous h → HasJGrowth h →
      Integrable h (μ : Measure X) ∧ ∀ n, Integrable h (μs n : Measure X) := by
    rintro h hhc ⟨A, B, hA, hB, hAB⟩
    have hdom : ∀ ν : ProbabilityMeasure X, Integrable (fun x => j ‖x‖) (ν : Measure X) →
        Integrable h (ν : Measure X) := fun ν hν =>
      ((integrable_const A).add (hν.const_mul B)).mono' hhc.aestronglyMeasurable
        (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hAB x)
    exact ⟨hdom μ hint, fun n => hdom (μs n) (hint_n n)⟩
  -- Step 3: the convex lattice cone `A` of strongly continuous, weakly l.s.c. functions
  -- satisfying `(5.1.38)` and `(5.1.39)`.
  let A : Set (X → ℝ) := {h |
    Continuous h ∧
    LowerSemicontinuous (fun z : WeakSpace ℝ X => h ((toWeakSpace ℝ X).symm z)) ∧
    HasJGrowth h ∧
    Tendsto (fun n => ∫ x, h x ∂(μs n : Measure X)) atTop (𝓝 (∫ x, h x ∂(μ : Measure X)))}
  -- Lower-semicontinuity integral bound for any continuous weakly l.s.c. `h` with `HasJGrowth h`.
  have hliminf_ge : ∀ {h : X → ℝ}, Continuous h →
      LowerSemicontinuous (fun z : WeakSpace ℝ X => h ((toWeakSpace ℝ X).symm z)) →
      HasJGrowth h →
      ((∫ x, h x ∂(μ : Measure X) : ℝ) : EReal) ≤
        atTop.liminf (fun n => ((∫ x, h x ∂(μs n : Measure X) : ℝ) : EReal)) := by
    intro h hhc hhlsc hhg
    obtain ⟨hh_int, hh_int_n⟩ := hint_of_growth hhc hhg
    have hneg_UI : UnifIntegrableWRT (fun x => (-(h x : EReal)).toENNReal)
        (Set.range fun n => (μs n : Measure X)) :=
      (hUI_of_growth hhg).mono_fun (fun x => by
        rw [← EReal.coe_neg, EReal.real_coe_toENNReal, Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (neg_le_abs _))
    have hres := d.erealIntegral_le_liminf_of_isWeaklyTight hμ hWT
      (g := fun x => (h x : EReal)) (continuous_coe_real_ereal.comp hhc).measurable hneg_UI
      (fun _ => (continuous_coe_real_ereal.comp_lowerSemicontinuous hhlsc
        (fun _ _ h => EReal.coe_le_coe_iff.mpr h)).lowerSemicontinuousOn _)
    rw [erealIntegral_coe hh_int] at hres
    simpa only [erealIntegral_coe (hh_int_n _)] using hres
  -- **Claim 1 (p. 116)**: if `f, g` are strongly continuous, weakly l.s.c., satisfy `(5.1.38)`,
  -- and `f + g ∈ A`, then `f ∈ A` and `g ∈ A`.
  have hClaim1 : ∀ {f g : X → ℝ},
      Continuous f → LowerSemicontinuous (fun z : WeakSpace ℝ X => f ((toWeakSpace ℝ X).symm z)) →
      HasJGrowth f →
      Continuous g → LowerSemicontinuous (fun z : WeakSpace ℝ X => g ((toWeakSpace ℝ X).symm z)) →
      HasJGrowth g →
      (fun x => f x + g x) ∈ A → f ∈ A ∧ g ∈ A := by
    intro f g hfc hflsc hfg hgc hglsc hgg hsum
    have hclaim_left : ∀ {u v : X → ℝ},
        Continuous u → LowerSemicontinuous (fun z : WeakSpace ℝ X => u ((toWeakSpace ℝ X).symm z)) →
        HasJGrowth u →
        Continuous v → LowerSemicontinuous (fun z : WeakSpace ℝ X => v ((toWeakSpace ℝ X).symm z)) →
        HasJGrowth v →
        Tendsto (fun n => ∫ x, (u x + v x) ∂(μs n : Measure X)) atTop
          (𝓝 (∫ x, (u x + v x) ∂(μ : Measure X))) →
        Tendsto (fun n => ∫ x, u x ∂(μs n : Measure X)) atTop
          (𝓝 (∫ x, u x ∂(μ : Measure X))) := by
      intro u v huc hulsc hug hvc hvlsc hvg hlim_uv
      obtain ⟨hu_int, hu_int_n⟩ := hint_of_growth huc hug
      obtain ⟨hv_int, hv_int_n⟩ := hint_of_growth hvc hvg
      have hli_u := hliminf_ge huc hulsc hug
      have hli_v := hliminf_ge hvc hvlsc hvg
      have hlim_sum : Tendsto (fun n =>
          ((∫ x, u x ∂(μs n : Measure X) : ℝ) : EReal) +
          ((∫ x, v x ∂(μs n : Measure X) : ℝ) : EReal)) atTop
          (𝓝 (((∫ x, u x ∂(μ : Measure X) : ℝ) : EReal) +
            ((∫ x, v x ∂(μ : Measure X) : ℝ) : EReal))) := by
        have h1 := EReal.tendsto_coe.mpr hlim_uv
        have heq_μ : ∫ x, (u x + v x) ∂(μ : Measure X) =
            (∫ x, u x ∂(μ : Measure X)) + ∫ x, v x ∂(μ : Measure X) :=
          integral_add hu_int hv_int
        have heq_n : ∀ n, ∫ x, (u x + v x) ∂(μs n : Measure X) =
            (∫ x, u x ∂(μs n : Measure X)) + ∫ x, v x ∂(μs n : Measure X) :=
          fun n => integral_add (hu_int_n n) (hv_int_n n)
        simpa only [heq_μ, heq_n, EReal.coe_add] using h1
      -- Show `limsup ∫ u dμ_n ≤ ∫ u dμ` by writing `u = (u + v) - v`.
      have hls_u : atTop.limsup (fun n => ((∫ x, u x ∂(μs n : Measure X) : ℝ) : EReal)) ≤
          ((∫ x, u x ∂(μ : Measure X) : ℝ) : EReal) := by
        have hsub_eq : (fun n => ((∫ x, u x ∂(μs n : Measure X) : ℝ) : EReal)) =
            (fun n => ((∫ x, (u x + v x) ∂(μs n : Measure X) : ℝ) : EReal)) +
            (-(fun n => ((∫ x, v x ∂(μs n : Measure X) : ℝ) : EReal))) := by
          ext n
          rw [Pi.add_apply, Pi.neg_apply, integral_add (hu_int_n n) (hv_int_n n), EReal.coe_add,
            ← EReal.coe_neg, ← EReal.coe_add]
          congr 1; ring
        have hls_neg_v : atTop.limsup (-(fun n => ((∫ x, v x ∂(μs n : Measure X) : ℝ) : EReal))) ≤
            -((∫ x, v x ∂(μ : Measure X) : ℝ) : EReal) := by
          rw [EReal.limsup_neg]
          exact EReal.neg_le_neg_iff.mpr hli_v
        have hls_sum : atTop.limsup (fun n => ((∫ x, (u x + v x) ∂(μs n : Measure X) : ℝ) : EReal)) =
            ((∫ x, (u x + v x) ∂(μ : Measure X) : ℝ) : EReal) :=
          (EReal.tendsto_coe.mpr hlim_uv).limsup_eq
        calc atTop.limsup (fun n => ((∫ x, u x ∂(μs n : Measure X) : ℝ) : EReal))
            ≤ atTop.limsup (fun n => ((∫ x, (u x + v x) ∂(μs n : Measure X) : ℝ) : EReal)) +
              atTop.limsup (-(fun n => ((∫ x, v x ∂(μs n : Measure X) : ℝ) : EReal))) := by
                rw [hsub_eq]
                exact EReal.limsup_add_le
                  (Or.inl (by rw [hls_sum]; exact EReal.coe_ne_bot _))
                  (Or.inl (by rw [hls_sum]; exact EReal.coe_ne_top _))
          _ ≤ ((∫ x, (u x + v x) ∂(μ : Measure X) : ℝ) : EReal) +
              (-((∫ x, v x ∂(μ : Measure X) : ℝ) : EReal)) := by
                rw [hls_sum]
                exact add_le_add le_rfl hls_neg_v
          _ = ((∫ x, u x ∂(μ : Measure X) : ℝ) : EReal) := by
                rw [integral_add hu_int hv_int, ← EReal.coe_neg, ← EReal.coe_add]
                congr 1; ring
      exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hli_u hls_u)
    refine ⟨⟨hfc, hflsc, hfg, hclaim_left hfc hflsc hfg hgc hglsc hgg hsum.2.2.2⟩,
      ⟨hgc, hglsc, hgg, hclaim_left hgc hglsc hgg hfc hflsc hfg ?_⟩⟩
    simpa [add_comm] using hsum.2.2.2
  -- Cone & lattice & uniform-limit closure of `A`.
  have hA_add : ∀ {f g : X → ℝ}, f ∈ A → g ∈ A → (fun x => f x + g x) ∈ A := by
    rintro f g ⟨hfc, hflsc, ⟨A1, B1, hA1, hB1, h1⟩, hflim⟩
      ⟨hgc, hglsc, ⟨A2, B2, hA2, hB2, h2⟩, hglim⟩
    obtain ⟨hf_int, hf_int_n⟩ := hint_of_growth hfc ⟨A1, B1, hA1, hB1, h1⟩
    obtain ⟨hg_int, hg_int_n⟩ := hint_of_growth hgc ⟨A2, B2, hA2, hB2, h2⟩
    refine ⟨hfc.add hgc, hflsc.add hglsc,
      ⟨A1 + A2, B1 + B2, by positivity, by positivity, fun x => by
        calc |f x + g x| ≤ |f x| + |g x| := abs_add_le _ _
          _ ≤ (A1 + B1 * j ‖x‖) + (A2 + B2 * j ‖x‖) := add_le_add (h1 x) (h2 x)
          _ = (A1 + A2) + (B1 + B2) * j ‖x‖ := by ring⟩, ?_⟩
    have h1n : ∀ n, ∫ x, (f x + g x) ∂(μs n : Measure X) =
        (∫ x, f x ∂(μs n : Measure X)) + ∫ x, g x ∂(μs n : Measure X) :=
      fun n => integral_add (hf_int_n n) (hg_int_n n)
    rw [integral_add hf_int hg_int]
    simp_rw [h1n]
    exact hflim.add hglim
  have hA_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ {f : X → ℝ}, f ∈ A → (fun x => c * f x) ∈ A := by
    rintro c hc f ⟨hfc, hflsc, ⟨A1, B1, hA1, hB1, h1⟩, hflim⟩
    refine ⟨continuous_const.mul hfc, ?_,
      ⟨c * A1, c * B1, mul_nonneg hc hA1, mul_nonneg hc hB1, fun x => by
        rw [abs_mul, abs_of_nonneg hc]
        calc c * |f x| ≤ c * (A1 + B1 * j ‖x‖) := mul_le_mul_of_nonneg_left (h1 x) hc
          _ = c * A1 + (c * B1) * j ‖x‖ := by ring⟩, ?_⟩
    · exact (continuous_const.mul continuous_id).comp_lowerSemicontinuous hflsc
        (fun _ _ h => mul_le_mul_of_nonneg_left h hc)
    · simp_rw [integral_const_mul]
      exact hflim.const_mul c
  have hA_const : ∀ c : ℝ, (fun _ : X => c) ∈ A := by
    intro c
    refine ⟨continuous_const, lowerSemicontinuous_const,
      ⟨|c|, 0, abs_nonneg c, le_rfl, fun _ => by simp⟩, by simp⟩
  have hA_j : (fun x : X => j ‖x‖) ∈ A :=
    ⟨hj_norm_cont, hj_weak_lsc,
      ⟨0, 1, le_rfl, zero_le_one, fun x => by
        rw [abs_of_nonneg (hj_nonneg _ (norm_nonneg x))]; linarith⟩, hlim⟩
  have hA_min_max : ∀ {f g : X → ℝ}, f ∈ A → g ∈ A →
      (fun x => min (f x) (g x)) ∈ A ∧ (fun x => max (f x) (g x)) ∈ A := by
    intro f g hf hg
    rcases hf with ⟨hfc, hflsc, ⟨A1, B1, hA1, hB1, h1⟩, hflim⟩
    rcases hg with ⟨hgc, hglsc, ⟨A2, B2, hA2, hB2, h2⟩, hglim⟩
    have hsum : (fun x => min (f x) (g x) + max (f x) (g x)) ∈ A := by
      have heq : (fun x => min (f x) (g x) + max (f x) (g x)) = fun x => f x + g x := by
        ext x; exact min_add_max (f x) (g x)
      rw [heq]
      exact hA_add ⟨hfc, hflsc, ⟨A1, B1, hA1, hB1, h1⟩, hflim⟩
        ⟨hgc, hglsc, ⟨A2, B2, hA2, hB2, h2⟩, hglim⟩
    have hgrowth_min : HasJGrowth (fun x => min (f x) (g x)) :=
      ⟨max A1 A2, max B1 B2, le_trans hA1 (le_max_left _ _), le_trans hB1 (le_max_left _ _),
        fun x => by
          dsimp only
          rcases min_cases (f x) (g x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · exact (h1 x).trans (add_le_add (le_max_left _ _)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (hj_nonneg _ (norm_nonneg x))))
          · exact (h2 x).trans (add_le_add (le_max_right _ _)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (hj_nonneg _ (norm_nonneg x))))⟩
    have hgrowth_max : HasJGrowth (fun x => max (f x) (g x)) :=
      ⟨max A1 A2, max B1 B2, le_trans hA1 (le_max_left _ _), le_trans hB1 (le_max_left _ _),
        fun x => by
          dsimp only
          rcases max_cases (f x) (g x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
          · exact (h1 x).trans (add_le_add (le_max_left _ _)
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (hj_nonneg _ (norm_nonneg x))))
          · exact (h2 x).trans (add_le_add (le_max_right _ _)
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (hj_nonneg _ (norm_nonneg x))))⟩
    exact hClaim1 (hfc.min hgc) (hflsc.inf hglsc) hgrowth_min
      (hfc.max hgc) (hflsc.sup hglsc) hgrowth_max hsum
  -- Truncated affine functions `(5.1.41)` belong to `A`.
  have hA_trunc_affine : ∀ (l m a : ℝ) (y : X),
      (fun x : X => max (-l) (min (a + ⟪x, y⟫) m)) ∈ A := by
    intro l m a y
    let h : X → ℝ := fun x => max (-l) (min (a + ⟪x, y⟫) m)
    have hh_wcont : Continuous (fun z : WeakSpace ℝ X => h ((toWeakSpace ℝ X).symm z)) := by
      have heval : Continuous (fun z : WeakSpace ℝ X => ⟪(toWeakSpace ℝ X).symm z, y⟫) := by
        have h1 := WeakBilin.eval_continuous (topDualPairing ℝ X).flip (innerSL ℝ y)
        refine h1.congr (fun z => ?_)
        change ⟪y, (toWeakSpace ℝ X).symm z⟫ = ⟪(toWeakSpace ℝ X).symm z, y⟫
        exact real_inner_comm _ _
      exact continuous_const.max ((continuous_const.add heval).min continuous_const)
    have hh_cont : Continuous h :=
      hh_wcont.comp (toWeakSpaceCLM ℝ X).continuous
    have hh_bd : ∀ x, |h x| ≤ max |(-l)| |m| := by
      intro x
      rw [abs_le]
      constructor
      · have : -max |(-l)| |m| ≤ -l := by
          linarith [le_max_left |(-l)| |m|, neg_le_abs (-l)]
        exact this.trans (le_max_left _ _)
      · refine max_le ?_ ((min_le_right _ _).trans ((le_abs_self m).trans (le_max_right _ _)))
        exact (le_abs_self (-l)).trans (le_max_left _ _)
    have hh_growth : HasJGrowth h :=
      ⟨max |(-l)| |m|, 0, by positivity, le_rfl, fun x => by simpa using hh_bd x⟩
    refine ⟨hh_cont, hh_wcont.lowerSemicontinuous, hh_growth, ?_⟩
    exact (d.tendsto_integral_of_isWeaklyTight hμ hWT hh_cont.measurable
      (hUI_of_growth hh_growth) (fun _ => hh_wcont.continuousOn)).2.2
  -- **Claim 2 (p. 117)**: if `f ∈ A` and `θ : ℝ → ℝ` is bounded, monotone, uniformly continuous,
  -- then `θ ∘ f ∈ A`.
  have hClaim2 : ∀ {f : X → ℝ} {θ : ℝ → ℝ}, f ∈ A →
      Monotone θ → UniformContinuous θ → (∃ M : ℝ, ∀ t, |θ t| ≤ M) →
      (fun x => θ (f x)) ∈ A := by
    intro f θ hf hθ_mono hθ_uc hθ_bd
    rcases hf with ⟨hfc, hflsc, hfg, hflim⟩
    -- First handle bounded monotone `K`-Lipschitz `ψ`.
    have hLip : ∀ {K : ℝ≥0} {ψ : ℝ → ℝ}, 0 < K → LipschitzWith K ψ → Monotone ψ →
        (∃ M : ℝ, ∀ t, |ψ t| ≤ M) → (fun x => ψ (f x)) ∈ A := by
      rintro K ψ hK hψ_lip hψ_mono ⟨M, hM⟩
      -- Rescale to 1-Lipschitz: `φ t = (K : ℝ)⁻¹ * ψ t`.
      let φ : ℝ → ℝ := fun t => (K : ℝ)⁻¹ * ψ t
      have hK_pos : (0 : ℝ) < (K : ℝ) := hK
      have hφ_cont : Continuous φ := continuous_const.mul hψ_lip.continuous
      have hφ_mono : Monotone φ := fun a b hab =>
        mul_le_mul_of_nonneg_left (hψ_mono hab) (inv_nonneg.mpr hK_pos.le)
      have hsub_mono : Monotone (fun t => t - φ t) := by
        intro a b hab
        have hdist := hψ_lip.dist_le_mul b a
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hψ_mono hab)),
          abs_of_nonneg (sub_nonneg.mpr hab)] at hdist
        have hstep : φ b - φ a ≤ b - a := by
          dsimp [φ]
          rw [← mul_sub, inv_mul_le_iff₀ hK_pos]
          exact hdist
        linarith
      have hφ_growth : HasJGrowth (fun x => φ (f x)) :=
        ⟨(K : ℝ)⁻¹ * max M 0, 0, by positivity, le_rfl, fun x => by
          rw [zero_mul, add_zero, abs_mul, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
          exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _))
            (inv_nonneg.mpr hK_pos.le)⟩
      rcases hfg with ⟨Af, Bf, hAf, hBf, hfAB⟩
      have hsub_growth : HasJGrowth (fun x => f x - φ (f x)) :=
        ⟨Af + (K : ℝ)⁻¹ * max M 0, Bf, by positivity, hBf, fun x => by
          have hφ_x : |φ (f x)| ≤ (K : ℝ)⁻¹ * max M 0 := by
            rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hK_pos.le)]
            exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _))
              (inv_nonneg.mpr hK_pos.le)
          calc |f x - φ (f x)| ≤ |f x| + |φ (f x)| := abs_sub _ _
            _ ≤ (Af + Bf * j ‖x‖) + (K : ℝ)⁻¹ * max M 0 := add_le_add (hfAB x) hφ_x
            _ = (Af + (K : ℝ)⁻¹ * max M 0) + Bf * j ‖x‖ := by ring⟩
      have hsum_A : (fun x => φ (f x) + (f x - φ (f x))) ∈ A := by
        have heq : (fun x => φ (f x) + (f x - φ (f x))) = f := by ext x; ring
        rw [heq]
        exact ⟨hfc, hflsc, ⟨Af, Bf, hAf, hBf, hfAB⟩, hflim⟩
      have hφ_A : (fun x => φ (f x)) ∈ A :=
        (hClaim1 (hφ_cont.comp hfc) (hφ_cont.comp_lowerSemicontinuous hflsc hφ_mono) hφ_growth
          ((continuous_id.sub hφ_cont).comp hfc)
          ((continuous_id.sub hφ_cont).comp_lowerSemicontinuous hflsc hsub_mono)
          hsub_growth hsum_A).1
      have hscale := hA_smul hK_pos.le hφ_A
      have heq_ψ : (fun x => (K : ℝ) * φ (f x)) = fun x => ψ (f x) := by
        ext x
        dsimp [φ]
        rw [mul_inv_cancel_left₀ hK_pos.ne']
      rwa [heq_ψ] at hscale
    -- Now pass to uniform limit for general bounded monotone uniformly continuous `θ`.
    rcases hθ_bd with ⟨M, hM⟩
    have hθ_growth : HasJGrowth (fun x => θ (f x)) :=
      ⟨max M 0, 0, le_max_right _ _, le_rfl, fun x => by
        rw [zero_mul, add_zero]
        exact (hM (f x)).trans (le_max_left _ _)⟩
    refine ⟨hθ_uc.continuous.comp hfc,
      hθ_uc.continuous.comp_lowerSemicontinuous hflsc hθ_mono, hθ_growth, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, ψ, hK, hψ_lip, hψ_mono, hψ_bd, hψ_err⟩ :=
      exists_lipschitz_monotone_approx hθ_mono hθ_uc ⟨M, hM⟩ (show 0 < ε / 3 by positivity)
    have hψ_A := hLip hK hψ_lip hψ_mono hψ_bd
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hψ_A.2.2.2 (ε / 3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hθ_int, hθ_int_n⟩ := hint_of_growth (hθ_uc.continuous.comp hfc) hθ_growth
    obtain ⟨hψ_int, hψ_int_n⟩ := hint_of_growth hψ_A.1 hψ_A.2.2.1
    have hdiff_bound : ∀ ν : ProbabilityMeasure X,
        Integrable (fun x => θ (f x)) (ν : Measure X) →
        Integrable (fun x => ψ (f x)) (ν : Measure X) →
        |∫ x, θ (f x) ∂(ν : Measure X) - ∫ x, ψ (f x) ∂(ν : Measure X)| ≤ ε / 3 := by
      intro ν h1 h2
      rw [← integral_sub h1 h2]
      have := norm_integral_le_of_norm_le_const (μ := (ν : Measure X))
        (f := fun x => θ (f x) - ψ (f x)) (C := ε / 3)
        (Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_sub_comm]; exact hψ_err (f x))
      simpa using this
    have h1 := hdiff_bound (μs n) (hθ_int_n n) (hψ_int_n n)
    have h2 := hdiff_bound μ hθ_int hψ_int
    have h3 : |∫ x, ψ (f x) ∂(μs n : Measure X) - ∫ x, ψ (f x) ∂(μ : Measure X)| < ε / 3 := by
      simpa [Real.dist_eq] using hN n hn
    change dist (∫ x, θ (f x) ∂(μs n : Measure X)) (∫ x, θ (f x) ∂(μ : Measure X)) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2, abs_lt.mp h3]
  -- Step 4 (`(5.1.43)`): `x ↦ min ‖x - y‖ k ∈ A` for every `y ∈ X` and `k ≥ 0`.
  have hA_norm_sq_trunc : ∀ R : ℝ, 0 ≤ R → (fun x : X => min (‖x‖ ^ 2) (R ^ 2)) ∈ A := by
    intro R hR
    -- Construct `θ_R : ℝ → ℝ` with `θ_R (j r) = min (r^2) (R^2)` for `r ≥ 0`.
    let invJ : ℝ → ℝ := fun s =>
      if h : 0 ≤ s then Classical.choose (hj_surj h) else 0
    have hinvJ_nonneg : ∀ s, 0 ≤ invJ s := by
      intro s
      by_cases hs : 0 ≤ s
      · simp only [invJ, hs, ↓reduceDIte]
        exact (Classical.choose_spec (hj_surj hs)).1
      · simp [invJ, hs]
    have hinvJ_spec : ∀ {s : ℝ}, 0 ≤ s → j (invJ s) = s := by
      intro s hs
      simp only [invJ, hs, ↓reduceDIte]
      exact (Classical.choose_spec (hj_surj hs)).2
    have hinvJ_j : ∀ {r : ℝ}, 0 ≤ r → invJ (j r) = r := by
      intro r hr
      have hjr : 0 ≤ j r := hj_nonneg r hr
      exact hj_mono.injOn (hinvJ_nonneg _) hr (hinvJ_spec hjr)
    have hinvJ_mono : Monotone invJ := by
      intro s₁ s₂ hle
      by_cases h1 : 0 ≤ s₁
      · have h2 : 0 ≤ s₂ := h1.trans hle
        by_contra hgt; push Not at hgt
        have := hj_mono (hinvJ_nonneg s₂) (hinvJ_nonneg s₁) hgt
        rw [hinvJ_spec h1, hinvJ_spec h2] at this
        linarith
      · simp only [invJ, h1, ↓reduceDIte]
        exact hinvJ_nonneg s₂
    let θR : ℝ → ℝ := fun s => min (invJ s ^ 2) (R ^ 2)
    have hθR_mono : Monotone θR := fun s₁ s₂ hle =>
      min_le_min_right _ (pow_le_pow_left₀ (hinvJ_nonneg s₁) (hinvJ_mono hle) 2)
    have hθR_bd : ∃ M : ℝ, ∀ s, |θR s| ≤ M :=
      ⟨R ^ 2, fun s => by
        rw [abs_of_nonneg (le_min (sq_nonneg _) (sq_nonneg _))]
        exact min_le_right _ _⟩
    -- Continuity of `invJ` on `[0, j R]` via compact-to-T2 homeomorphism of `j` on `[0, R]`.
    have hθR_cont : Continuous θR := by
      have hinvJ_cont : ContinuousOn invJ (Set.Icc 0 (j R)) := by
        let fIcc : Set.Icc (0 : ℝ) R → Set.Icc (0 : ℝ) (j R) :=
          fun t => ⟨j t.1, hj_nonneg _ t.2.1, hj_mono.monotoneOn t.2.1 hR t.2.2⟩
        have hf_cont : Continuous fIcc :=
          Continuous.subtype_mk (hj_cont.mono (fun _ ht => ht.1)).domRestrict _
        have hf_bij : Function.Bijective fIcc := by
          constructor
          · intro a b hab
            ext
            exact hj_mono.injOn a.2.1 b.2.1 (congrArg Subtype.val hab)
          · rintro ⟨s, hs0, hsR⟩
            refine ⟨⟨invJ s, hinvJ_nonneg s, ?_⟩, by ext; exact hinvJ_spec hs0⟩
            by_contra hgt; push Not at hgt
            have := hj_mono hR (hinvJ_nonneg s) hgt
            rw [hinvJ_spec hs0] at this
            linarith
        let hhomeo := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fIcc hf_bij) hf_cont
        rw [continuousOn_iff_continuous_domRestrict]
        have heq : (Set.Icc 0 (j R)).domRestrict invJ = fun s => (hhomeo.symm s).1 := by
          ext s
          have h1 : hhomeo (hhomeo.symm s) = s := hhomeo.apply_symm_apply s
          have h2 : j (hhomeo.symm s).1 = s.1 := congrArg Subtype.val h1
          exact hj_mono.injOn (hinvJ_nonneg s.1) (hhomeo.symm s).2.1 ((hinvJ_spec s.2.1).trans h2.symm)
        rw [heq]
        exact continuous_subtype_val.comp hhomeo.symm.continuous
      have hθR_Icc : ContinuousOn θR (Set.Icc 0 (j R)) :=
        fun s hs => ((hinvJ_cont s hs).pow 2).min continuousWithinAt_const
      have hθR_le0 : ∀ s ≤ 0, θR s = 0 := by
        intro s hs
        have h0 : invJ s = 0 := by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · have h0_le : j 0 ≤ 0 := by
              obtain ⟨r, hr0, hr0_eq⟩ := hj_surj (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
              exact (hj_mono.monotoneOn le_rfl hr0 hr0).trans_eq hr0_eq
            have hj0 : j 0 = 0 := le_antisymm h0_le (hj_nonneg 0 le_rfl)
            exact hj_mono.injOn (hinvJ_nonneg 0) le_rfl ((hinvJ_spec le_rfl).trans hj0.symm)
          · simp [invJ, not_le.mpr hlt]
        simp [θR, h0, sq_nonneg R]
      have hθR_geR : ∀ s ≥ j R, θR s = R ^ 2 := by
        intro s hs
        have hs0 : 0 ≤ s := (hj_nonneg R hR).trans hs
        have hRle : R ≤ invJ s := by
          by_contra hlt; push Not at hlt
          have := hj_mono (hinvJ_nonneg s) hR hlt
          rw [hinvJ_spec hs0] at this
          linarith
        exact min_eq_right (pow_le_pow_left₀ hR hRle 2)
      -- Glue continuity on `(-∞, 0]`, `[0, j R]`, and `[j R, ∞)`.
      have h1 : ContinuousOn θR (Set.Iic 0) :=
        continuousOn_const.congr (fun s hs => hθR_le0 s hs)
      have h2 : ContinuousOn θR (Set.Ici (j R)) :=
        continuousOn_const.congr (fun s hs => hθR_geR s hs)
      have h12 : ContinuousOn θR (Set.Iic (j R)) := by
        have hunion : Set.Iic (j R) = Set.Iic 0 ∪ Set.Icc 0 (j R) := by
          ext s; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Icc]
          constructor
          · intro h; rcases le_total s 0 with h0 | h0
            · exact Or.inl h0
            · exact Or.inr ⟨h0, h⟩
          · rintro (h0 | ⟨_, h⟩)
            · exact h0.trans (hj_nonneg R hR)
            · exact h
        rw [hunion]
        exact h1.union_of_isClosed hθR_Icc isClosed_Iic isClosed_Icc
      have hall : ContinuousOn θR Set.univ := by
        have hunion : (Set.univ : Set ℝ) = Set.Iic (j R) ∪ Set.Ici (j R) := by
          ext s; simp
        rw [hunion]
        exact h12.union_of_isClosed h2 isClosed_Iic isClosed_Ici
      exact continuousOn_univ.mp hall
    -- Uniform continuity of `θ_R` (constant outside `[0, j R]`).
    have hθR_uc : UniformContinuous θR := by
      have hcomp_uc : UniformContinuousOn θR (Set.Icc (-1) (j R + 1)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hθR_cont.continuousOn
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hcomp_uc ε hε
      refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun a b hab => ?_⟩
      have hdist1 : |a - b| < 1 := by
        simpa [Real.dist_eq] using hab.trans_le (min_le_right _ _)
      have hdist0 : dist a b < δ₀ := hab.trans_le (min_le_left _ _)
      have hle0 : ∀ s ≤ 0, θR s = 0 := by
        intro s hs
        have h0 : invJ s = 0 := by
          rcases eq_or_lt_of_le hs with rfl | hlt
          · have h0_le : j 0 ≤ 0 := by
              obtain ⟨r, hr0, hr0_eq⟩ := hj_surj (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl)
              exact (hj_mono.monotoneOn le_rfl hr0 hr0).trans_eq hr0_eq
            have hj0 : j 0 = 0 := le_antisymm h0_le (hj_nonneg 0 le_rfl)
            exact hj_mono.injOn (hinvJ_nonneg 0) le_rfl ((hinvJ_spec le_rfl).trans hj0.symm)
          · simp [invJ, not_le.mpr hlt]
        simp [θR, h0, sq_nonneg R]
      have hgeR : ∀ s ≥ j R, θR s = R ^ 2 := by
        intro s hs
        have hs0 : 0 ≤ s := (hj_nonneg R hR).trans hs
        have hRle : R ≤ invJ s := by
          by_contra hlt; push Not at hlt
          have := hj_mono (hinvJ_nonneg s) hR hlt
          rw [hinvJ_spec hs0] at this
          linarith
        exact min_eq_right (pow_le_pow_left₀ hR hRle 2)
      by_cases ha : a ∈ Set.Icc (-1) (j R + 1) ∧ b ∈ Set.Icc (-1) (j R + 1)
      · exact hδ₀ a ha.1 b ha.2 hdist0
      · push Not at ha
        rcases le_or_gt a (-1) with ha1 | ha1
        · have hb0 : b ≤ 0 := by linarith [abs_sub_le_iff.mp hdist1.le]
          rw [hle0 a (by linarith), hle0 b hb0, dist_self]; exact hε
        · rcases le_or_gt b (-1) with hb1 | hb1
          · have ha0 : a ≤ 0 := by linarith [abs_sub_le_iff.mp hdist1.le]
            rw [hle0 a ha0, hle0 b (by linarith), dist_self]; exact hε
          · rcases le_or_gt (j R + 1) a with ha2 | ha2
            · have hbR : j R ≤ b := by linarith [abs_sub_le_iff.mp hdist1.le]
              rw [hgeR a (by linarith), hgeR b hbR, dist_self]; exact hε
            · have hb2 : j R + 1 < b := by
                have := ha ⟨ha1.le, ha2.le⟩
                simp only [Set.mem_Icc, not_and_or, not_le] at this
                rcases this with h | h
                · linarith
                · exact h
              have haR : j R ≤ a := by linarith [abs_sub_le_iff.mp hdist1.le]
              rw [hgeR a haR, hgeR b (by linarith), dist_self]; exact hε
    have hcomp := hClaim2 hA_j hθR_mono hθR_uc hθR_bd
    have heq : (fun x : X => θR (j ‖x‖)) = fun x : X => min (‖x‖ ^ 2) (R ^ 2) := by
      ext x
      simp [θR, hinvJ_j (norm_nonneg x)]
    rwa [heq] at hcomp
  have hA_dist_trunc : ∀ (y : X) (k : ℝ), 0 ≤ k → (fun x : X => min ‖x - y‖ k) ∈ A := by
    intro y k hk
    -- Define `ψ_k(t) = min (√(max t 0)) k`, bounded, monotone, uniformly continuous.
    let ψk : ℝ → ℝ := fun t => min (Real.sqrt (max t 0)) k
    have hψk_mono : Monotone ψk := fun a b hab =>
      min_le_min_right _ (Real.sqrt_le_sqrt (max_le_max_right 0 hab))
    have hψk_cont : Continuous ψk :=
      (Real.continuous_sqrt.comp (continuous_id.max continuous_const)).min continuous_const
    have hψk_bd : ∃ M : ℝ, ∀ t, |ψk t| ≤ M :=
      ⟨k, fun t => by
        rw [abs_of_nonneg (le_min (Real.sqrt_nonneg _) hk)]
        exact min_le_right _ _⟩
    have hψk_uc : UniformContinuous ψk := by
      have hcomp_uc : UniformContinuousOn ψk (Set.Icc (-1) (k ^ 2 + 1)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hψk_cont.continuousOn
      rw [Metric.uniformContinuous_iff]
      intro ε hε
      obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hcomp_uc ε hε
      refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun a b hab => ?_⟩
      have hdist1 : |a - b| < 1 := by simpa [Real.dist_eq] using hab.trans_le (min_le_right _ _)
      have hdist0 : dist a b < δ₀ := hab.trans_le (min_le_left _ _)
      have hle0 : ∀ t ≤ 0, ψk t = 0 := fun t ht => by
        simp [ψk, max_eq_right ht, hk]
      have hgeK : ∀ t ≥ k ^ 2, ψk t = k := fun t ht => by
        have ht0 : 0 ≤ t := (sq_nonneg k).trans ht
        rw [show ψk t = min (Real.sqrt t) k from by simp [ψk, max_eq_left ht0]]
        exact min_eq_right (by rw [← Real.sqrt_sq hk]; exact Real.sqrt_le_sqrt ht)
      by_cases ha : a ∈ Set.Icc (-1) (k ^ 2 + 1) ∧ b ∈ Set.Icc (-1) (k ^ 2 + 1)
      · exact hδ₀ a ha.1 b ha.2 hdist0
      · push Not at ha
        rcases le_or_gt a (-1) with ha1 | ha1
        · have hb0 : b ≤ 0 := by linarith [abs_sub_le_iff.mp hdist1.le]
          rw [hle0 a (by linarith), hle0 b hb0, dist_self]; exact hε
        · rcases le_or_gt b (-1) with hb1 | hb1
          · have ha0 : a ≤ 0 := by linarith [abs_sub_le_iff.mp hdist1.le]
            rw [hle0 a ha0, hle0 b (by linarith), dist_self]; exact hε
          · rcases le_or_gt (k ^ 2 + 1) a with ha2 | ha2
            · have hbK : k ^ 2 ≤ b := by linarith [abs_sub_le_iff.mp hdist1.le]
              rw [hgeK a (by linarith), hgeK b hbK, dist_self]; exact hε
            · have hb2 : k ^ 2 + 1 < b := by
                have := ha ⟨ha1.le, ha2.le⟩
                simp only [Set.mem_Icc, not_and_or, not_le] at this
                rcases this with h | h
                · linarith
                · exact h
              have haK : k ^ 2 ≤ a := by linarith [abs_sub_le_iff.mp hdist1.le]
              rw [hgeK a haK, hgeK b (by linarith), dist_self]; exact hε
    -- For every `l : ℕ`, `g̃_{l,k} ∈ A` (taking `R = √(l + k^2)` and `m = k^2`).
    let gtilde : ℕ → X → ℝ := fun l x =>
      ψk (‖x‖ ^ 2 + max (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2))
    have hgtilde_A : ∀ l : ℕ, gtilde l ∈ A := by
      intro l
      let R : ℝ := Real.sqrt ((l : ℝ) + k ^ 2)
      have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
      have hR_sq : R ^ 2 = (l : ℝ) + k ^ 2 := Real.sq_sqrt (by positivity)
      let fR : X → ℝ := fun x => min (‖x‖ ^ 2) (R ^ 2)
      let glm : X → ℝ := fun x => max (-(l : ℝ)) (min (‖y‖ ^ 2 + ⟪x, (-2 : ℝ) • y⟫) (k ^ 2))
      have hfR_A : fR ∈ A := hA_norm_sq_trunc R hR_nonneg
      have hglm_A : glm ∈ A := hA_trunc_affine (l : ℝ) (k ^ 2) (‖y‖ ^ 2) ((-2 : ℝ) • y)
      have hcomp := hClaim2 (hA_add hfR_A hglm_A) hψk_mono hψk_uc hψk_bd
      have heq : (fun x => ψk (fR x + glm x)) = gtilde l := by
        ext x
        have hlin : ‖y‖ ^ 2 + ⟪x, (-2 : ℝ) • y⟫ = -2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
          rw [real_inner_smul_right]; ring
        dsimp [fR, glm, gtilde]
        rw [hlin]
        -- Case split on whether `‖x‖^2 ≤ R^2` and whether `-2⟪x,y⟫ + ‖y‖^2 ≤ k^2`.
        by_cases h1 : ‖x‖ ^ 2 ≤ R ^ 2
        · rw [min_eq_left h1]
          by_cases h2 : -2 * ⟪x, y⟫ + ‖y‖ ^ 2 ≤ k ^ 2
          · rw [min_eq_left h2]
          · push Not at h2
            rw [min_eq_right h2.le]
            have hge1 : k ^ 2 ≤ ‖x‖ ^ 2 + max (-(l : ℝ)) (k ^ 2) := by
              linarith [sq_nonneg ‖x‖, le_max_right (-(l : ℝ)) (k ^ 2)]
            have hge2 : k ^ 2 ≤ ‖x‖ ^ 2 + max (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
              linarith [sq_nonneg ‖x‖, le_max_right (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2)]
            have hψ_eq : ∀ t ≥ k ^ 2, ψk t = k := fun t ht => by
              have ht0 : 0 ≤ t := (sq_nonneg k).trans ht
              rw [show ψk t = min (Real.sqrt t) k from by simp [ψk, max_eq_left ht0]]
              exact min_eq_right (by rw [← Real.sqrt_sq hk]; exact Real.sqrt_le_sqrt ht)
            rw [hψ_eq _ hge1, hψ_eq _ hge2]
        · push Not at h1
          rw [min_eq_right h1.le]
          have hge1 : k ^ 2 ≤ R ^ 2 + max (-(l : ℝ)) (min (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) (k ^ 2)) := by
            linarith [hR_sq, le_max_left (-(l : ℝ)) (min (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) (k ^ 2))]
          have hge2 : k ^ 2 ≤ ‖x‖ ^ 2 + max (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
            linarith [hR_sq, h1, le_max_left (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2)]
          have hψ_eq : ∀ t ≥ k ^ 2, ψk t = k := fun t ht => by
            have ht0 : 0 ≤ t := (sq_nonneg k).trans ht
            rw [show ψk t = min (Real.sqrt t) k from by simp [ψk, max_eq_left ht0]]
            exact min_eq_right (by rw [← Real.sqrt_sq hk]; exact Real.sqrt_le_sqrt ht)
          rw [hψ_eq _ hge1, hψ_eq _ hge2]
      rwa [heq] at hcomp
    -- Now pass to the limit `l → ∞` to obtain `min ‖x - y‖ k ∈ A`.
    have hgtilde_ge : ∀ l x, min ‖x - y‖ k ≤ gtilde l x := by
      intro l x
      have harg : ‖x - y‖ ^ 2 ≤ ‖x‖ ^ 2 + max (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) := by
        rw [norm_sub_sq_real]
        linarith [le_max_right (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2)]
      have h1 : Real.sqrt (‖x - y‖ ^ 2) ≤
          Real.sqrt (max (‖x‖ ^ 2 + max (-(l : ℝ)) (-2 * ⟪x, y⟫ + ‖y‖ ^ 2)) 0) :=
        Real.sqrt_le_sqrt (harg.trans (le_max_left _ _))
      rw [Real.sqrt_sq (norm_nonneg _)] at h1
      exact min_le_min_right k h1
    have hgtilde_tendsto : ∀ x : X, Tendsto (fun l : ℕ => gtilde l x) atTop (𝓝 (min ‖x - y‖ k)) := by
      intro x
      obtain ⟨L, hL⟩ := exists_nat_gt (2 * ‖x‖ * ‖y‖)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨L, fun l hl => ?_⟩)
      have hle : -(l : ℝ) ≤ -2 * ⟪x, y⟫ + ‖y‖ ^ 2 := by
        have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
        have hLle : (L : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        nlinarith [sq_nonneg ‖y‖]
      dsimp [gtilde, ψk]
      rw [max_eq_right hle,
        show ‖x‖ ^ 2 + (-2 * ⟪x, y⟫ + ‖y‖ ^ 2) = ‖x - y‖ ^ 2 by rw [norm_sub_sq_real]; ring,
        max_eq_left (sq_nonneg ‖x - y‖), Real.sqrt_sq (norm_nonneg _)]
    have hgtilde_int_tendsto : Tendsto (fun l : ℕ => ∫ x, gtilde l x ∂(μ : Measure X)) atTop
        (𝓝 (∫ x, min ‖x - y‖ k ∂(μ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => k)
        (fun l => (hgtilde_A l).1.aestronglyMeasurable) (integrable_const k)
        (fun l => Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (le_min (Real.sqrt_nonneg _) hk)]
          exact min_le_right _ _)
        (Eventually.of_forall hgtilde_tendsto)
    have hfn_cont : Continuous (fun x : X => min ‖x - y‖ k) :=
      (continuous_id.sub continuous_const).norm.min continuous_const
    have hfn_wlsc : LowerSemicontinuous (fun z : WeakSpace ℝ X =>
        min ‖(toWeakSpace ℝ X).symm z - y‖ k) :=
      (lowerSemicontinuous_norm_sub_weakSpace y).inf lowerSemicontinuous_const
    have hfn_growth : HasJGrowth (fun x : X => min ‖x - y‖ k) :=
      ⟨k, 0, hk, le_rfl, fun x => by
        rw [zero_mul, add_zero, abs_of_nonneg (le_min (norm_nonneg _) hk)]
        exact min_le_right _ _⟩
    refine ⟨hfn_cont, hfn_wlsc, hfn_growth, ?_⟩
    have hli := hliminf_ge hfn_cont hfn_wlsc hfn_growth
    have hls : atTop.limsup (fun n => ((∫ x, min ‖x - y‖ k ∂(μs n : Measure X) : ℝ) : EReal)) ≤
        ((∫ x, min ‖x - y‖ k ∂(μ : Measure X) : ℝ) : EReal) := by
      have hle_l : ∀ l : ℕ,
          atTop.limsup (fun n => ((∫ x, min ‖x - y‖ k ∂(μs n : Measure X) : ℝ) : EReal)) ≤
          ((∫ x, gtilde l x ∂(μ : Measure X) : ℝ) : EReal) := by
        intro l
        have hstep : atTop.limsup (fun n => ((∫ x, min ‖x - y‖ k ∂(μs n : Measure X) : ℝ) : EReal)) ≤
            atTop.limsup (fun n => ((∫ x, gtilde l x ∂(μs n : Measure X) : ℝ) : EReal)) := by
          refine limsup_le_limsup (Eventually.of_forall fun n => EReal.coe_le_coe_iff.mpr ?_)
          exact integral_mono ((hint_of_growth hfn_cont hfn_growth).2 n)
            ((hint_of_growth (hgtilde_A l).1 (hgtilde_A l).2.2.1).2 n) (hgtilde_ge l)
        exact hstep.trans_eq (EReal.tendsto_coe.mpr (hgtilde_A l).2.2.2).limsup_eq
      exact ge_of_tendsto (EReal.tendsto_coe.mpr hgtilde_int_tendsto) (Eventually.of_forall hle_l)
    exact EReal.tendsto_coe.mp (tendsto_of_le_liminf_of_limsup_le hli hls)
  -- Step 5: every `coneBCF` (and `-coneBCF`) from `NarrowTests.lean` has converging integrals!
  have hneg_cone_A : ∀ t : ℚ × ℕ × Finset ℕ, (fun x : X => -(coneBCF t x)) ∈ A := by
    rintro ⟨c, k, s⟩
    -- Prove by `Finset.induction` on `s` that `-coneMax c k s ∈ A`.
    change (fun x : X => -(s.fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n))) ∈ A
    induction s using Finset.induction with
    | empty =>
      simpa using hA_const (-(c : ℝ))
    | insert a s ha ih =>
      have heq : (fun x : X =>
          -((insert a s).fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n))) =
          fun x : X => min (-(coneHeight a - (k : ℝ) * dist x (coneCenter a)))
            (-(s.fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n))) := by
        ext x
        rw [Finset.fold_insert ha]
        simp [min_def, max_def]
        split_ifs <;> linarith
      -- Truncate the single term at `-(c : ℝ)` since `-(s.fold max c ...) ≤ -c`!
      have hle_c : ∀ x : X,
          -(s.fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n)) ≤ -(c : ℝ) :=
        fun x => neg_le_neg (le_coneMax (c : ℝ) (k : ℝ) s x)
      have heq_trunc : (fun x : X =>
          min (-(coneHeight a - (k : ℝ) * dist x (coneCenter a)))
            (-(s.fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n)))) =
          fun x : X =>
          min (min (-(coneHeight a - (k : ℝ) * dist x (coneCenter a))) (-(c : ℝ)))
            (-(s.fold max (c : ℝ) fun n => coneHeight n - (k : ℝ) * dist x (coneCenter n))) := by
        ext x
        rw [min_assoc, min_eq_right (hle_c x)]
      rw [heq, heq_trunc]
      have hterm_A : (fun x : X =>
          min (-(coneHeight a - (k : ℝ) * dist x (coneCenter a))) (-(c : ℝ))) ∈ A := by
        rcases eq_or_ne k 0 with rfl | hk0
        · simpa using hA_const (min (-coneHeight a) (-(c : ℝ)))
        · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)
          let M : ℝ := max ((coneHeight a - (c : ℝ)) / (k : ℝ)) 0
          have hM_nonneg : 0 ≤ M := le_max_right _ _
          have h1 : (fun x : X => -coneHeight a + (k : ℝ) * min ‖x - coneCenter a‖ M) ∈ A :=
            hA_add (hA_const (-coneHeight a))
              (hA_smul hk_pos.le (hA_dist_trunc (coneCenter a) M hM_nonneg))
          have h2 : (fun x : X => min (-coneHeight a + (k : ℝ) * min ‖x - coneCenter a‖ M) (-(c : ℝ))) ∈ A :=
            (hA_min_max h1 (hA_const (-(c : ℝ)))).1
          have hmatch : (fun x : X => min (-coneHeight a + (k : ℝ) * min ‖x - coneCenter a‖ M) (-(c : ℝ))) =
              fun x : X => min (-(coneHeight a - (k : ℝ) * dist x (coneCenter a))) (-(c : ℝ)) := by
            ext x
            rw [dist_eq_norm]
            by_cases hlt : coneHeight a - (c : ℝ) ≤ 0
            · have hM0 : M = 0 := max_eq_right (div_nonpos_of_nonpos_of_nonneg hlt hk_pos.le)
              rw [hM0, min_eq_right (norm_nonneg _), mul_zero, add_zero]
              have hge1 : -(c : ℝ) ≤ -coneHeight a := by linarith
              have hge2 : -(c : ℝ) ≤ -(coneHeight a - (k : ℝ) * ‖x - coneCenter a‖) := by
                have := mul_nonneg hk_pos.le (norm_nonneg (x - coneCenter a))
                linarith
              rw [min_eq_right hge1, min_eq_right hge2]
            · push Not at hlt
              have hM_eq : M = (coneHeight a - (c : ℝ)) / (k : ℝ) :=
                max_eq_left (div_nonneg hlt.le hk_pos.le)
              rw [hM_eq]
              by_cases hx : ‖x - coneCenter a‖ ≤ (coneHeight a - (c : ℝ)) / (k : ℝ)
              · rw [min_eq_left hx]
                congr 1; ring
              · push Not at hx
                rw [min_eq_right hx.le, mul_div_cancel₀ _ hk_pos.ne']
                have hge1 : -(c : ℝ) ≤ -coneHeight a + (coneHeight a - (c : ℝ)) := by linarith
                have hge2 : -(c : ℝ) ≤ -(coneHeight a - (k : ℝ) * ‖x - coneCenter a‖) := by
                  have := (div_lt_iff₀ hk_pos).mp hx
                  linarith
                rw [min_eq_right hge1, min_eq_right hge2]
          rwa [hmatch] at h2
      exact (hA_min_max hterm_A ih).1
  -- Step 6: conclude strong narrow convergence `μ_n → μ` via `NarrowTests.tendsto_of_forall_approx`.
  refine tendsto_of_forall_approx
    (C₀ := Set.range coneBCF ∪ Set.range fun t => -coneBCF (X := X) t)
    (C := Set.univ) ?_ ?_ ?_ (by simp [Submodule.span_univ])
  · rintro h (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · have ht := (hneg_cone_A t).2.2.2
      simp_rw [integral_neg] at ht
      simpa using ht.neg
    · exact (hneg_cone_A t).2.2.2
  · intro f _ ε hε
    obtain ⟨t, hle, hint_le⟩ := exists_cone_le_integral_add f (μ : Measure X) hε
    exact ⟨coneBCF t, Or.inl ⟨t, rfl⟩, hle, hint_le⟩
  · intro f _ ε hε
    obtain ⟨t, hle, hint_le⟩ := exists_cone_le_integral_add (-f) (μ : Measure X) hε
    refine ⟨-coneBCF t, Or.inr ⟨t, rfl⟩, fun x => ?_, ?_⟩
    · have hx : coneBCF t x ≤ -f x := hle x
      change f x ≤ -(coneBCF t x)
      linarith
    · simp only [BoundedContinuousFunction.coe_neg, Pi.neg_apply, integral_neg] at hint_le ⊢
      linarith

/-- AGS Theorem 5.1.13, (5.1.37), using nonnegative integrals. A finite limit guarantees
that the moments are eventually finite and permits infinite moments at earlier indices. — codex -/
theorem tendsto_of_tendsto_weakNormProb_of_tendsto_lintegral_j
    {j : ℝ → ℝ} (hj_cont : ContinuousOn j (Set.Ici 0)) (hj_mono : StrictMonoOn j (Set.Ici 0))
    (hj_maps : Set.MapsTo j (Set.Ici 0) (Set.Ici 0)) (hj_surj : Set.SurjOn j (Set.Ici 0) (Set.Ici 0))
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hfin : (∫⁻ x, ENNReal.ofReal (j ‖x‖) ∂μ.toMeasure) < ∞)
    (hlim : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (j ‖x‖) ∂(μs n).toMeasure) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (j ‖x‖) ∂μ.toMeasure))) : Tendsto μs atTop (𝓝 μ) := by
  let J (x : X) := j ‖x‖
  let M (ν : ProbabilityMeasure X) := ∫⁻ x, ENNReal.ofReal (J x) ∂ν.toMeasure
  have hJ : Continuous J := hj_cont.comp_continuous continuous_norm (fun x => norm_nonneg x)
  have hpos (x : X) : 0 ≤ J x := hj_maps (norm_nonneg x)
  have hint (ν : ProbabilityMeasure X) (hν : M ν < ∞) : Integrable J ν.toMeasure := by
    refine ⟨hJ.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖J x‖ₑ ∂ν.toMeasure) < ∞
    simpa only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (hpos _)] using hν
  have heq (ν : ProbabilityMeasure X) : ∫ x, J x ∂ν.toMeasure = (M ν).toReal :=
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hpos) hJ.aestronglyMeasurable
  have hev : ∀ᶠ n in atTop, M (μs n) < ∞ := hlim.eventually (gt_mem_nhds hfin)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  apply (tendsto_add_atTop_iff_nat N).mp
  refine d.tendsto_of_tendsto_weakNormProb_of_tendsto_j hj_cont hj_mono hj_maps hj_surj
    (hμ.comp (tendsto_add_atTop_nat N)) (hint μ hfin)
    (fun n => hint _ (hN (n + N) (Nat.le_add_left _ _))) ?_
  change Tendsto (fun n => ∫ x, J x ∂(μs (n + N)).toMeasure) atTop (𝓝 (∫ x, J x ∂μ.toMeasure))
  simp only [heq]
  exact ((ENNReal.tendsto_toReal hfin.ne).comp hlim).comp (tendsto_add_atTop_nat N)

/-- **Corollary of Theorem 5.1.13 for `p`-moments (`p > 0`)**: weak narrow convergence
`μ_n → μ` in `P(X_ϖ)` together with `∫ ‖x‖^p dμ_n → ∫ ‖x‖^p dμ < ∞` implies strong narrow
convergence `μ_n → μ` in `P(X)`. -/
theorem tendsto_of_tendsto_weakNormProb_of_tendsto_moment
    {p : ℝ} (hp : 0 < p)
    {μ : ProbabilityMeasure X} {μs : ℕ → ProbabilityMeasure X}
    (hμ : Tendsto (fun n => d.toWeakNormProb (μs n)) atTop (𝓝 (d.toWeakNormProb μ)))
    (hint : Integrable (fun x => ‖x‖ ^ p) (μ : Measure X))
    (hint_n : ∀ n, Integrable (fun x => ‖x‖ ^ p) (μs n : Measure X))
    (hlim : Tendsto (fun n => ∫ x, ‖x‖ ^ p ∂(μs n : Measure X)) atTop
      (𝓝 (∫ x, ‖x‖ ^ p ∂(μ : Measure X)))) :
    Tendsto μs atTop (𝓝 μ) := by
  refine d.tendsto_of_tendsto_weakNormProb_of_tendsto_j (j := fun r => r ^ p) ?_ ?_ ?_ ?_
    hμ hint hint_n hlim
  · exact (continuous_id.rpow_const fun _ => Or.inr hp.le).continuousOn
  · exact Real.strictMonoOn_rpow_Ici_of_exponent_pos hp
  · intro r hr
    exact Real.rpow_nonneg hr p
  · intro y hy
    refine ⟨y ^ p⁻¹, Real.rpow_nonneg hy _, ?_⟩
    dsimp only
    rw [← Real.rpow_mul hy, inv_mul_cancel₀ hp.ne', Real.rpow_one]

end WeakNormData

end Theorem5113

end GradientFlows
