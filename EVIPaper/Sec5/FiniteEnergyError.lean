module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.MS.FiniteEnergyGeodesic
public import EVIPaper.Sec5.MSDischarge
import Mathlib.Tactic

/-! codex. The compact-flow conclusion and its pointwise and uniform approximation bounds on a specified flow. -/

@[expose] public section
namespace EVIPaper.Sec5

open Sec2 Set

variable {X : Type*} [MetricSpace X]

/-- Equation (2.30) for an exact scheme and the flow from its initial node.
This form allows every positive step satisfying the printed spectral bound. -/
def FiniteEnergyMSError (φ : X → EReal) (lam : ℝ) (S : ℝ → X → X) : Prop :=
  ∀ {τ : ℝ} {U : ℕ → X}, 0 < τ → 12 * ell lam * τ ≤ 1 → IsMMScheme φ τ U →
    ∀ {t : ℝ}, 0 ≤ t →
      dist (S t (U 0)) (piecewiseConstant τ U t) ≤
        10 * (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) ^ (1 / 4 : ℝ) *
          Real.exp (6 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ)) *
          Real.sqrt ((φ (U 0)).toReal - (moreauYosida φ
            (∫ r in (0 : ℝ)..3 * Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)),
                Real.exp (-ell lam * r)) (U 0)).toReal)

/-- The printed error estimate holds on any supplied global EVI flow.
Weak convexity is required only for pairs in the finite-energy domain. -/
theorem finiteEnergyMSError_of_flow {φ : X → EReal} {lam : ℝ} {S : ℝ → X → X}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hS : IsEVIFlow φ lam univ S) :
    FiniteEnergyMSError φ lam S := by
  intro τ U hτ hsmall hU t ht
  have hS' := isEVIFlow_mono_lam hS (neg_ell_le lam)
  have hsmall' : -12 * (-ell lam) * τ ≤ 1 := by simpa only [neg_mul_neg] using hsmall
  have h := prelim_eq_MSerror hbot hlsc (neg_nonpos.mpr (ell_nonneg lam)) (hw.mono (neg_ell_le lam))
    hS' (subset_univ _) hτ hsmall' hU (mem_univ (U 0)) ht
  simpa only [dist_self, mul_zero, zero_add, neg_mul_neg] using h

end EVIPaper.Sec5

namespace EVIPaper.Sec5

open Sec2 Set

section Flow

variable {Y : Type*} [MetricSpace Y] {φ : Y → EReal} {lam : ℝ} {F : ℝ → Y → Y}

/-- The integral EVI theorem on the whole space and its finite-energy approximations.
The same flow appears in the error estimate, every interpolation limit and the contraction. -/
structure FiniteEnergyMMFlow (φ : Y → EReal) (lam : ℝ) (F : ℝ → Y → Y) : Prop where
  flow : IsEVIFlow φ lam univ F
  unique : ∀ (x : Y) (u : ℝ → Y), IsEVISolution φ lam u → StartsAt u x →
    ∀ t : ℝ, 0 < t → u t = F t x
  contraction : ∀ (x y : Y) (t : ℝ), 0 ≤ t →
    dist (F t x) (F t y) ≤ Real.exp (-lam * t) * dist x y
  pointwise : FiniteEnergyMSError φ lam F
  convergence : ∀ x ∈ dom φ, ∀ T : ℝ, 0 ≤ T →
    FiniteEnergyMMConvergence φ F x T (min 1 (1 / (12 * ell lam + 1)))

/-- Every already supplied global EVI flow satisfies the full finite-energy estimates. -/
theorem finiteEnergyMMFlow_of_flow (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hF : IsEVIFlow φ lam univ F) :
    FiniteEnergyMMFlow φ lam F := by
  refine ⟨hF, fun x u hu hux t ht ↦
    evi_unique hu (hF.solution x (mem_univ x)) hux (hF.startsAt x (mem_univ x)) ht,
    fun x y t ht ↦ evi_flow_contraction hF (mem_univ x) (mem_univ y) ht,
    finiteEnergyMSError_of_flow hbot hlsc hw hF, ?_⟩
  intro x hx T hT
  have hF' := isEVIFlow_mono_lam hF (neg_ell_le lam)
  have h := finiteEnergy_mm_convergence hbot hlsc (neg_nonpos.mpr (ell_nonneg lam))
    (hw.mono (neg_ell_le lam)) hF' (subset_univ _) hx hT
  simpa only [abs_neg, abs_of_nonneg (ell_nonneg lam)] using h

end Flow

end EVIPaper.Sec5

namespace EVIPaper.Sec5

open MeasureTheory Set Filter Topology Sec2 Real
variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ} {S : ℝ → X → X}

private theorem integratedTime_one_lower {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    1 / (ℓ + 1) ≤ mmIntegratedTime (-ℓ) 1 := by
  rcases hℓ.eq_or_lt with rfl | hp
  · norm_num [mmIntegratedTime]
  have hden : 0 < ℓ + 1 := by positivity
  have h := Real.add_one_le_exp ℓ
  have he := Real.exp_pos ℓ
  unfold mmIntegratedTime
  rw [intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hp.ne'),
    integral_exp, mul_zero, mul_one, Real.exp_zero, Real.exp_neg, smul_eq_mul]
  field_simp [hp.ne', hden.ne', he.ne']
  nlinarith only [h, mul_nonneg hp.le (sub_nonneg.mpr h)]

/-- The quadratic bound in the proof of Theorem 5.24 holds even when the observer has
infinite energy. The constant is nonnegative and the coefficient is exactly `ell lam + 1`. -/
theorem finiteEnergy_quadratic_lower (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hF : IsEVIFlow φ lam univ S) (x : X) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ y : X, ((-a - (ell lam + 1) * dist x y ^ 2 : ℝ) : EReal) ≤ φ y := by
  let ℓ := ell lam
  let σ := mmIntegratedTime (-ℓ) 1
  have hℓ : 0 ≤ ℓ := ell_nonneg lam
  have hσ : 0 < σ := mmIntegratedTime_pos _ one_pos
  have hmin : 1 / (ℓ + 1) ≤ σ := integratedTime_one_lower hℓ
  have hb : 1 / (2 * σ) ≤ ℓ + 1 := by
    have h' := (div_le_iff₀ (show 0 < ℓ + 1 by positivity)).mp hmin
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [h', mul_pos hσ (show 0 < ℓ + 1 by positivity)]
  have hf := isEVIFlow_mono_lam hF (neg_ell_le lam)
  have hsol := hf.solution x (mem_univ x)
  have hbound : φ (S 1 x) ≤ moreauYosida φ σ x :=
    ms_envelope_ge hbot hlsc hsol (hf.startsAt x (mem_univ x)) one_pos
  refine ⟨max 0 (-(φ (S 1 x)).toReal), le_max_left _ _, ?_⟩
  intro y
  rcases eq_or_lt_of_le (le_top : φ y ≤ ⊤) with hy | hy
  · rw [hy]
    exact le_top
  have hd := hbound.trans (moreauYosida_le_mmFunctional φ σ x y hσ.ne')
  rw [mmFunctional, ← coe_toReal_of_mem_dom hbot (hsol.mem_dom 1 one_pos),
    ← coe_toReal_of_mem_dom hbot (show y ∈ dom φ from hy), ← EReal.coe_add,
    EReal.coe_le_coe_iff] at hd
  rw [← coe_toReal_of_mem_dom hbot (show y ∈ dom φ from hy), EReal.coe_le_coe_iff]
  change -max 0 (-(φ (S 1 x)).toReal) - (ℓ + 1) * dist x y ^ 2 ≤ _
  have hc := mul_le_mul_of_nonneg_right hb (sq_nonneg (dist x y))
  rw [one_div_mul_eq_div] at hc
  linarith only [hd, hc, le_max_right (0 : ℝ) (-(φ (S 1 x)).toReal)]

/-- At each finite-energy datum the envelope is finite for every sufficiently small
positive parameter and tends monotonically to the starting energy. -/
theorem finiteEnergy_envelope_of_flow (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hF : IsEVIFlow φ lam univ S) {x : X} (hx : x ∈ dom φ) :
    (∀ᶠ σ : ℝ in 𝓝[>] (0 : ℝ), ⊥ < moreauYosida φ σ x ∧ moreauYosida φ σ x < ⊤) ∧
      AntitoneOn (fun σ ↦ moreauYosida φ σ x) (Ioi 0) ∧
      Tendsto (fun σ ↦ moreauYosida φ σ x) (𝓝[>] (0 : ℝ)) (𝓝 (φ x)) := by
  have hlim := ms_envelope_tendsto hbot hlsc (hF.solution x (mem_univ x))
    (hF.startsAt x (mem_univ x))
  refine ⟨?_, fun _ hσ _ _ hle ↦ moreauYosida_antitone φ x hσ hle, hlim⟩
  filter_upwards [hlim.eventually (eventually_gt_nhds (bot_lt_iff_ne_bot.mpr (hbot x)))]
    with σ hσ
  exact ⟨hσ, (moreauYosida_le φ σ x).trans_lt hx⟩

/-- The companion finite-slope bound (2.31) at the same convexity parameter and flow. -/
theorem finiteEnergy_slope_error (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : WeaklyGeodesicallyConvex φ lam) (hF : IsEVIFlow φ lam univ S)
    {τ : ℝ} (hτ : 0 < τ) (hs : 12 * ell lam * τ ≤ 1) {U : ℕ → X}
    (hU : IsMMScheme φ τ U) (hfin : metricSlope φ (U 0) < ⊤) (x : X) {t : ℝ} (ht : 0 ≤ t) :
    dist (S t x) (piecewiseConstant τ U t) ≤ Real.exp (ell lam * t) * dist x (U 0) +
      (Real.sqrt (τ * ((⌈t / τ⌉₊ : ℝ) * τ)) + ((⌈t / τ⌉₊ : ℝ) * τ - t)) *
      Real.exp (3 * ell lam * ((⌈t / τ⌉₊ : ℝ) * τ)) * slopeR φ (U 0) := by
  have h := prelim_MS_error_slope hbot hlsc (neg_nonpos.mpr (ell_nonneg lam))
    (hw.mono (neg_ell_le lam)) (isEVIFlow_mono_lam hF (neg_ell_le lam)) (subset_univ _)
    hτ (by simpa only [neg_mul_neg] using hs) hU hfin (mem_univ x) ht
  simpa only [neg_neg, neg_mul_neg] using h

end EVIPaper.Sec5
