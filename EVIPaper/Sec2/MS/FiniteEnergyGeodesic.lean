module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MMInterpolation
public import EVIPaper.Sec2.MS.FiniteEnergyConstant
public import EVIPaper.Sec2.MS.QuarterRate
import Mathlib.Tactic

/-! codex. Uniform convergence and its quarter-power rate for arbitrary finite-energy data. -/

@[expose] public section
namespace EVIPaper.Sec2

open Set Filter
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- The common error modulus, with the exact integrated-envelope constants. -/
noncomputable def mmCombinedError (φ : X → EReal) (S : ℝ → X → X) (x : X)
    (lam T τ : ℝ) : ℝ :=
  quarterRateModulus (mmEnvelopeCoeff lam (T + 1)) (mmStepBudget φ S x lam T)
    (mmEnvelopeGap φ x lam (T + 1)) τ

variable {φ : X → EReal} {lam : ℝ} {D : Set X} {S : ℝ → X → X} {x : X}

/-- The deterministic modulus has the stated little-o quarter-power rate. -/
theorem mmCombinedError_tendsto (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    Tendsto (fun τ ↦ τ ^ (-1 / 4 : ℝ) * mmCombinedError φ S x lam T τ)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  quarterRateModulus_tendsto _ _
    (mmEnvelopeGap_tendsto hbot hlsc hlam hS hD hx (by linarith only [hT]))

/-- Both the distance to the piecewise-constant scheme and the total flow error
are bounded uniformly over all choices of the interpolating geodesic segments. -/
theorem finiteEnergy_geodesic_error (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T τ : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hsmall : -12 * lam * τ ≤ 1)
    {U : ℕ → X} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U)
    {u : ℝ → X} (hu : IsGeodesicInterpolant τ U u) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (u t) (piecewiseConstant τ U t) ≤
        Real.sqrt (2 * mmStepBudget φ S x lam T) * Real.sqrt τ ∧
      dist (u t) (S t x) ≤ mmCombinedError φ S x lam T τ := by
  have hstep := hu.dist_piecewiseConstant_le hτ hτ₁
    (finiteEnergy_step_length hbot hlsc hlam hw hS hD hx hT hτ hτ₁ hsmall hU₀ hU) ht
  refine ⟨hstep, ?_⟩
  have hc := finiteEnergy_constant_error hbot hlsc hlam hw hS hD hx hT hτ hτ₁ hsmall hU₀ hU ht
  rw [dist_comm (S t x)] at hc
  exact (dist_triangle (u t) (piecewiseConstant τ U t) (S t x)).trans
    (by simpa only [mmCombinedError, quarterRateModulus, add_comm] using add_le_add hstep hc)

/-- The exact spectral cutoff is positive for every real convexity parameter. -/
theorem mmQuarterCutoff_pos (lam : ℝ) : 0 < min 1 (1 / (12 * |lam| + 1)) := by positivity

/-- Uniform little-o convergence from every finite-energy datum, on a supplied
flow, simultaneously for the constant and all given geodesic interpolants. -/
theorem finiteEnergy_mm_convergence (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hlam : lam ≤ 0) (hw : WeaklyGeodesicallyConvex φ lam)
    (hS : IsEVIFlow φ lam D S) (hD : dom φ ⊆ D) (hx : x ∈ dom φ)
    {T : ℝ} (hT : 0 ≤ T) :
    FiniteEnergyMMConvergence φ S x T (min 1 (1 / (12 * |lam| + 1))) := by
  refine ⟨mmCombinedError φ S x lam T, mmCombinedError_tendsto hbot hlsc hlam hS hD hx hT, ?_⟩
  intro τ hτ hcut U hU₀ hU t ht
  have hτ₁ := hcut.trans (min_le_left _ _)
  have hsmall : -12 * lam * τ ≤ 1 := by
    have hp : 0 < 12 * |lam| + 1 := by positivity
    have he := (le_div_iff₀ hp).mp (hcut.trans (min_le_right _ _))
    rw [abs_of_nonpos hlam] at he
    nlinarith only [he, hτ]
  constructor
  · have hc := finiteEnergy_constant_error hbot hlsc hlam hw hS hD hx hT hτ hτ₁ hsmall hU₀ hU ht
    rw [dist_comm] at hc
    exact hc.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  · intro u hu
    exact (finiteEnergy_geodesic_error hbot hlsc hlam hw hS hD hx hT hτ hτ₁ hsmall
      hU₀ hU hu ht).2

end EVIPaper.Sec2
