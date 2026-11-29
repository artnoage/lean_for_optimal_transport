module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.FiniteEnergyError
import Mathlib.Tactic

/-! codex. Finite-energy minimizing movements for the abstract measure interface, including the enlarged-envelope step bound. -/

@[expose] public section
namespace EVIPaper.Sec5.MeasureInterface

open Sec2 Set

variable {Y : Type*} [MetricSpace Y] {𝓔 : Y → EReal}

/-- Uniform convergence from finite-energy data in Theorem `cp:main`(ii), from
Theorem `prelim:MS-error`(a) on a specified EVI flow for either sign of λ. (codex) -/
theorem finiteEnergy_mm_convergence (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) {S : ℝ → Y → Y}
    (hS : IsEVIFlow 𝓔 lam univ S) {x : Y} (hx : x ∈ dom 𝓔) {T : ℝ} (hT : 0 ≤ T) :
    FiniteEnergyMMConvergence 𝓔 S x T (min 1 (1 / (12 * ell lam + 1))) := by
  have h := Sec2.finiteEnergy_mm_convergence I.neverBot I.lsc
    (neg_nonpos.mpr (ell_nonneg lam)) (hw.mono (neg_ell_le lam))
    (isEVIFlow_mono_lam hS (neg_ell_le lam)) (subset_univ _) hx hT
  simpa only [abs_neg, abs_of_nonneg (ell_nonneg lam)] using h

/-- Every exact scheme has a geodesic interpolant: weak convexity supplies
joining segments between its finite-energy nodes. Global geodesicity is unused. -/
theorem exists_scheme_interpolant (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ x ∈ dom 𝓔,
      ∃ U : ℕ → Y, U 0 = x ∧ IsMMScheme 𝓔 τ U ∧
        ∃ u : ℝ → Y, IsGeodesicInterpolant τ U u := by
  obtain ⟨τe, hτe, hex⟩ := I.exists_scheme
  refine ⟨τe, hτe, fun τ hτ hle x hx ↦ ?_⟩
  obtain ⟨U, hU₀, hU⟩ := hex τ hτ hle x hx
  exact ⟨U, hU₀, hU, hU.exists_geodesicInterpolant hτ hw⟩

/-- The complete finite-energy minimizing-movement conclusion on the same flow
as cp_main': uniqueness, contraction, the literal pointwise estimate (2.30),
infinite-scheme and interpolant existence, and uniform little-o convergence
over every choice of schemes and interpolating geodesics. -/
theorem cp_main_finiteEnergy [CompleteSpace Y] (I : MeasureInterface 𝓔) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex 𝓔 lam) :
    ∃ S : ℝ → Y → Y, IsEVIFlow 𝓔 lam univ S ∧
      (∀ (x : Y) (u : ℝ → Y), IsEVISolution 𝓔 lam u → StartsAt u x →
        ∀ t : ℝ, 0 < t → u t = S t x) ∧
      (∀ (x y : Y) (t : ℝ), 0 ≤ t →
        dist (S t x) (S t y) ≤ Real.exp (-lam * t) * dist x y) ∧
      FiniteEnergyMSError 𝓔 lam S ∧
      (∃ τe : ℝ, 0 < τe ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τe → ∀ x ∈ dom 𝓔,
        ∃ U : ℕ → Y, U 0 = x ∧ IsMMScheme 𝓔 τ U ∧
          ∃ u : ℝ → Y, IsGeodesicInterpolant τ U u) ∧
      ∀ x ∈ dom 𝓔, ∀ T : ℝ, 0 ≤ T →
        FiniteEnergyMMConvergence 𝓔 S x T (min 1 (1 / (12 * ell lam + 1))) := by
  obtain ⟨S, hS, huniq, hcontr, _⟩ := I.cp_main' hw
  exact ⟨S, hS, huniq, hcontr, finiteEnergyMSError_of_flow I.neverBot I.lsc hw hS,
    I.exists_scheme_interpolant hw, fun _ hx _ hT ↦ I.finiteEnergy_mm_convergence hw hS hx hT⟩

end EVIPaper.Sec5.MeasureInterface

namespace EVIPaper.Sec5

open Sec2 Set Filter Real
open scoped Topology

variable {Y : Type*} [MetricSpace Y] {φ : Y → EReal}

/-- The (T+2) guard of the original linear-envelope proof. -/
theorem linear_envelope_guard {T ℓ τ σ : ℝ} (hT : 0 ≤ T) (hℓ : 0 ≤ ℓ) (hτ : 0 < τ)
    (hguard : τ ≤ 1 / (144 * (ℓ + 1) ^ 2 * (T + 2)))
    (hσ : σ ≤ 3 * √(τ * (T + 2))) : 2 * (ℓ + 1) * σ ≤ 1 / 2 := by
  have hden : 0 < 144 * (ℓ + 1) ^ 2 * (T + 2) := by positivity
  have hmul := (le_div_iff₀ hden).mp hguard
  have hquad : (12 * (ℓ + 1) * √(τ * (T + 2))) ^ 2 ≤ 1 := by
    calc
      _ = 144 * (ℓ + 1) ^ 2 * (√(τ * (T + 2))) ^ 2 := by ring
      _ = 144 * (ℓ + 1) ^ 2 * (τ * (T + 2)) := by rw [sq_sqrt (by positivity)]
      _ ≤ 1 := by linarith only [hmul]
  have hroot : 12 * (ℓ + 1) * √(τ * (T + 2)) ≤ 1 := by
    nlinarith only [hquad, sq_nonneg (12 * (ℓ + 1) * √(τ * (T + 2)) - 1)]
  have h := mul_le_mul_of_nonneg_left hσ (show 0 ≤ 2 * (ℓ + 1) by positivity)
  linarith only [hroot, h]

/-- Every positive Moreau scale up to the enlarged linear scale has finite energy. -/
theorem MeasureInterface.finite_guarded_linear_envelope (I : MeasureInterface φ) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex φ lam) {x : Y} (hx : x ∈ dom φ) {T τ σ : ℝ} (hT : 0 ≤ T)
    (hτ : 0 < τ) (hguard : τ ≤ 1 / (144 * (ell lam + 1) ^ 2 * (T + 2)))
    (hσ : 0 < σ) (hσb : σ ≤ 3 * √(τ * (T + 2))) :
    ⊥ < moreauYosida φ σ x ∧ moreauYosida φ σ x < ⊤ := by
  obtain ⟨z, hz, _, _⟩ := I.recovery x hx
  obtain ⟨⟨j, hj⟩, hfin⟩ := hz 0
  have hscale := linear_envelope_guard hT (ell_nonneg lam) hτ hguard hσb
  have hlo := prelim_envelope_lower (I.quadratic_lower hw (I.dens_subset_dom j hj) hfin x)
    hσ (by linarith only [hscale])
  exact ⟨(EReal.bot_lt_coe _).trans_le hlo, (moreauYosida_le φ σ x).trans_lt hx⟩

/-- The real gap at the linear scale converges to zero as the step decreases. -/
theorem MeasureInterface.tendsto_linear_envelope_gap (I : MeasureInterface φ) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex φ lam) {x : Y} (hx : x ∈ dom φ) {H : ℝ} (hH : 0 < H) :
    Tendsto (fun τ : ℝ ↦ (φ x).toReal - (moreauYosida φ (3 * √(τ * H)) x).toReal)
      (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun τ : ℝ ↦ 3 * √(τ * H)) := by fun_prop
  have hR : Tendsto (fun τ : ℝ ↦ 3 * √(τ * H)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with τ hτ
      have hp : 0 < τ := hτ
      exact (show 0 < 3 * √(τ * H) by positivity)
  have hreal := (EReal.tendsto_toReal (ne_of_lt hx) (I.neverBot x)).comp
    ((I.cp_main_envelope hw hx).comp hR)
  simpa only [Function.comp_def, sub_self] using
    (tendsto_const_nhds (x := (φ x).toReal)).sub hreal

/-- The error bound with the original linear-scale defect, uniformly on the closed horizon. -/
theorem MeasureInterface.finiteEnergy_guarded_linear_error (I : MeasureInterface φ) {lam : ℝ}
    (hw : WeaklyGeodesicallyConvex φ lam) {F : ℝ → Y → Y} (hF : IsEVIFlow φ lam univ F)
    {x : Y} (hx : x ∈ dom φ) {T τ t : ℝ} (hT : 0 ≤ T) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hs : 12 * ell lam * τ ≤ 1) (hguard : τ ≤ 1 / (144 * (ell lam + 1) ^ 2 * (T + 2)))
    {U : ℕ → Y} (hU₀ : U 0 = x) (hU : IsMMScheme φ τ U) (ht : t ∈ Icc 0 T) :
    dist (F t x) (piecewiseConstant τ U t) ≤ mmEnvelopeCoeff (-ell lam) (T + 1) *
      √((φ x).toReal - (moreauYosida φ (3 * √(τ * (T + 1))) x).toReal) *
      τ ^ (1 / 4 : ℝ) := by
  have hℓ := ell_nonneg lam
  have hneg := neg_nonpos.mpr hℓ
  have hH : 0 < T + 1 := by positivity
  have he := finiteEnergy_constant_error I.neverBot I.lsc hneg (hw.mono (neg_ell_le lam))
    (isEVIFlow_mono_lam hF (neg_ell_le lam)) (subset_univ _) hx hT hτ hτ1
    (by simpa only [neg_mul_neg] using hs) hU₀ hU ht
  have htime := mmEnvelopeScale_bounds hneg hH hτ
  have henl : 3 * √(τ * (T + 1)) ≤ 3 * √(τ * (T + 2)) := by
    gcongr
    linarith
  have hf := I.finite_guarded_linear_envelope hw hx hT hτ hguard
    (show 0 < 3 * √(τ * (T + 1)) by positivity) henl
  have heint := I.finite_guarded_linear_envelope hw hx hT hτ hguard
    htime.1 (htime.2.trans henl)
  have hanti := moreauYosida_antitone φ x htime.1 htime.2
  have hreal := EReal.toReal_le_toReal hanti hf.1.ne' heint.2.ne
  have hgap : mmEnvelopeGap φ x (-ell lam) (T + 1) τ ≤
      (φ x).toReal - (moreauYosida φ (3 * √(τ * (T + 1))) x).toReal :=
    sub_le_sub_left hreal _
  exact he.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sqrt_le_sqrt hgap) (mmEnvelopeCoeff_pos _ hH).le) (rpow_nonneg hτ.le _))

end EVIPaper.Sec5
