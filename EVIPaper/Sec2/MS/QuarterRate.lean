module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.EVI
import Mathlib.Tactic

/-! codex. One error bound for all exact schemes and interpolants and its uniform convergence consequences. -/

@[expose] public section
namespace EVIPaper.Sec2

open Set Filter
open scoped Topology

/-- Uniform convergence with a quarter-power little-o modulus, simultaneously
over all schemes, all supplied geodesic interpolants, and all times in [0,T]. -/
def FiniteEnergyMMConvergence {X : Type*} [PseudoMetricSpace X] (φ : X → EReal)
    (S : ℝ → X → X) (x : X) (T τstar : ℝ) : Prop :=
  ∃ η : ℝ → ℝ,
    Tendsto (fun τ ↦ τ ^ (-1 / 4 : ℝ) * η τ) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ τ : ℝ, 0 < τ → τ ≤ τstar → ∀ U : ℕ → X, U 0 = x → IsMMScheme φ τ U →
      ∀ t ∈ Icc (0 : ℝ) T, dist (piecewiseConstant τ U t) (S t x) ≤ η τ ∧
        ∀ u : ℝ → X, IsGeodesicInterpolant τ U u → dist (u t) (S t x) ≤ η τ

theorem FiniteEnergyMMConvergence.mono_cutoff {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {S : ℝ → X → X} {x : X} {T a b : ℝ}
    (h : FiniteEnergyMMConvergence φ S x T a) (hba : b ≤ a) :
    FiniteEnergyMMConvergence φ S x T b := by
  obtain ⟨η, hη, hb⟩ := h
  exact ⟨η, hη, fun τ hτ hτb ↦ hb τ hτ (hτb.trans hba)⟩

/-- The normalized little-o statement implies convergence of the error modulus itself. -/
theorem tendsto_zero_of_quarter_normalized {η : ℝ → ℝ}
    (hη : Tendsto (fun τ ↦ τ ^ (-1 / 4 : ℝ) * η τ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto η (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hp : Tendsto (fun τ : ℝ ↦ τ ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4) (Or.inr (by norm_num))).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hh : Tendsto (fun τ ↦ τ ^ (1 / 4 : ℝ) * (τ ^ (-1 / 4 : ℝ) * η τ))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by simpa using hp.mul hη
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [← mul_assoc, ← Real.rpow_add hτ]
  norm_num

/-- The rate predicate entails ordinary uniform convergence, with one eventual
step-size range for every choice of scheme, interpolant, and time. -/
theorem FiniteEnergyMMConvergence.eventually_uniform {X : Type*} [PseudoMetricSpace X]
    {φ : X → EReal} {S : ℝ → X → X} {x : X} {T τstar : ℝ}
    (h : FiniteEnergyMMConvergence φ S x T τstar) (hstar : 0 < τstar)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ : ℝ in 𝓝[>] 0, ∀ U : ℕ → X, U 0 = x → IsMMScheme φ τ U →
      ∀ t ∈ Icc (0 : ℝ) T, dist (piecewiseConstant τ U t) (S t x) < ε ∧
        ∀ u : ℝ → X, IsGeodesicInterpolant τ U u → dist (u t) (S t x) < ε := by
  obtain ⟨η, hη, hb⟩ := h
  have he : ∀ᶠ τ in 𝓝[>] (0 : ℝ), η τ < ε :=
    (tendsto_zero_of_quarter_normalized hη).eventually (eventually_lt_nhds hε)
  filter_upwards [he, Ioc_mem_nhdsGT hstar] with τ hτε hτ
  intro U hU₀ hU t ht
  have hbound := hb τ hτ.1 hτ.2 U hU₀ hU t ht
  exact ⟨hbound.1.trans_lt hτε, fun u hu ↦ (hbound.2 u hu).trans_lt hτε⟩

/-- The sum of the envelope error and the distance to one adjacent step. -/
noncomputable def quarterRateModulus (C B : ℝ) (gap : ℝ → ℝ) (τ : ℝ) : ℝ :=
  C * Real.sqrt (gap τ) * τ ^ (1 / 4 : ℝ) + Real.sqrt (2 * B) * Real.sqrt τ

/-- The square-root step term is of smaller order than the quarter-power scale. -/
theorem quarterRateModulus_normalized {C B τ : ℝ} {gap : ℝ → ℝ} (hτ : 0 < τ) :
    τ ^ (-1 / 4 : ℝ) * quarterRateModulus C B gap τ =
      C * Real.sqrt (gap τ) + Real.sqrt (2 * B) * τ ^ (1 / 4 : ℝ) := by
  have hp : τ ^ (-1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ) = 1 := by
    rw [← Real.rpow_add hτ]
    norm_num
  have hs : τ ^ (-1 / 4 : ℝ) * Real.sqrt τ = τ ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hτ]
    norm_num
  calc
    _ = C * Real.sqrt (gap τ) * (τ ^ (-1 / 4 : ℝ) * τ ^ (1 / 4 : ℝ)) +
        Real.sqrt (2 * B) * (τ ^ (-1 / 4 : ℝ) * Real.sqrt τ) := by
      unfold quarterRateModulus
      ring
    _ = _ := by rw [hp, hs, mul_one]

/-- Only convergence of the real envelope gap is needed for the normalized rate. -/
theorem quarterRateModulus_tendsto (C B : ℝ) {gap : ℝ → ℝ}
    (hgap : Tendsto gap (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun τ ↦ τ ^ (-1 / 4 : ℝ) * quarterRateModulus C B gap τ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hg : Tendsto (fun τ ↦ C * Real.sqrt (gap τ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hgap).const_mul C
  have hp : Tendsto (fun τ : ℝ ↦ τ ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 4) (Or.inr (by norm_num))).tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have hsum := hg.add (hp.const_mul (Real.sqrt (2 * B)))
  apply (show Tendsto (fun τ ↦ C * Real.sqrt (gap τ) +
    Real.sqrt (2 * B) * τ ^ (1 / 4 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 0) from by simpa using hsum).congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (quarterRateModulus_normalized hτ).symm

end EVIPaper.Sec2

namespace EVIPaper.Sec2

open Set Filter
open scoped Topology

variable {X ι : Type*} [PseudoMetricSpace X] {φ : X → EReal} {F : ℝ → X → X}
  {x : X} {T τstar : ℝ} {l : Filter ι} {τ : ι → ℝ} {U : ι → ℕ → X}

theorem FiniteEnergyMMConvergence.tendstoUniformlyOn_piecewiseConstant
    (h : FiniteEnergyMMConvergence φ F x T τstar) (hstar : 0 < τstar)
    (hτ : Tendsto τ l (𝓝[>] (0 : ℝ)))
    (hU : ∀ᶠ i in l, U i 0 = x ∧ IsMMScheme φ (τ i) (U i)) :
    TendstoUniformlyOn (fun i ↦ piecewiseConstant (τ i) (U i)) (fun t ↦ F t x) l (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hτ.eventually (h.eventually_uniform hstar hε), hU] with i hi hUi
  intro t ht
  rw [dist_comm]
  exact (hi (U i) hUi.1 hUi.2 t ht).1

theorem FiniteEnergyMMConvergence.tendstoUniformlyOn_geodesic
    (h : FiniteEnergyMMConvergence φ F x T τstar) (hstar : 0 < τstar)
    (hτ : Tendsto τ l (𝓝[>] (0 : ℝ)))
    (hU : ∀ᶠ i in l, U i 0 = x ∧ IsMMScheme φ (τ i) (U i))
    {u : ι → ℝ → X} (hu : ∀ᶠ i in l, IsGeodesicInterpolant (τ i) (U i) (u i)) :
    TendstoUniformlyOn u (fun t ↦ F t x) l (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hτ.eventually (h.eventually_uniform hstar hε), hU, hu] with i hi hUi hui
  intro t ht
  rw [dist_comm]
  exact (hi (U i) hUi.1 hUi.2 t ht).2 (u i) hui

end EVIPaper.Sec2
