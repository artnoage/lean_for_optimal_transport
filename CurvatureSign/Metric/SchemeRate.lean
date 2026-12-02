module

/- Part of the formalisation of the CurvatureSign project: the rate and uniform convergence
   of exact minimizing movements after flow generation.
   Written by codex (OpenAI) under the direction of Vaios Laschos. -/

public import CurvatureSign.Flows.Limit

/-!
# Convergence of exact schemes after generation of the EVI flow

The last sentence of Theorem `t:main` gives a distance error of order `√τ` from finite-slope
initial points. The uniform convergence in Theorem `t:patch` holds on every bounded horizon.

An endpoint-admissible geodesic between finite-energy points remains in the domain.
Once the EVI flow exists, `cp_strong'` gives convexity on every subinterval of that
geodesic. The finite-slope error estimate of Muratori–Savaré (Corollary 5.6) then
applies on the closure of the domain.
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5
open CurvatureSign.Flows (pcInterp ceil_div_mul_lt)

variable {X : Type*} [MetricSpace X]

/-- **Theorem `t:main` (last sentence).** Once the EVI flow exists, every exact scheme
starting at the same finite-slope point has distance error at most a constant times `√τ`
uniformly on `[0,T]`, for `0 < τ ≤ 1` and `12 ℓ τ ≤ 1`, where `ℓ = max (-λ) 0`. -/
theorem t_main_scheme_rate {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S)
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : 12 * ell lam * τ ≤ 1)
    {U : ℕ → X} (hU : IsMMScheme φ τ U) (hU0 : U 0 = x₀)
    {T t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (pcInterp τ U t) (S t x₀) ≤
      ((Real.sqrt (T + 1) + 1) * Real.exp (3 * ell lam * (T + 1)) * slopeR φ x₀) *
        Real.sqrt τ := by
  have hfull : WeaklyGeodesicallyConvex φ lam := by
    intro x hx y hy
    obtain ⟨γ, hγ, he⟩ := hw x hx y hy
    refine ⟨γ, hγ, cp_strong' hbot hlsc hS hγ.1 ?_⟩
    intro s hs
    apply subset_closure
    exact (he (by simpa only [hγ.2.1] using hx) (by simpa only [hγ.2.2] using hy) s hs).trans_lt
      (EReal.coe_lt_top _)
  have hℓ := ell_nonneg lam
  have hflow := isEVIFlow_mono_lam hS (neg_ell_le lam)
  have h := prelim_MS_error_slope hbot hlsc (neg_nonpos.mpr hℓ) (hfull.mono (neg_ell_le lam))
    hflow subset_closure hτ (by linarith only [hsmall]) hU (hU0 ▸ hfin) (subset_closure hx₀) ht.1
  rw [hU0, dist_self, mul_zero, zero_add, show -3 * -ell lam = 3 * ell lam by ring] at h
  let tτ := (⌈t / τ⌉₊ : ℝ) * τ
  have hround : tτ < t + τ := ceil_div_mul_lt hτ ht.1
  have htime : tτ ≤ T + 1 := by linarith [ht.2]
  have hτsqrt : τ ≤ Real.sqrt τ := by
    calc τ = Real.sqrt (τ * τ) := (Real.sqrt_mul_self hτ.le).symm
         _ ≤ Real.sqrt τ := Real.sqrt_le_sqrt (mul_le_of_le_one_right hτ.le hτ1)
  have hfac : Real.sqrt (τ * tτ) + (tτ - t) ≤ Real.sqrt τ * (Real.sqrt (T + 1) + 1) := by
    rw [Real.sqrt_mul hτ.le, mul_add, mul_one]
    linarith only [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htime) (Real.sqrt_nonneg τ),
      hround, hτsqrt]
  have hexp : Real.exp (3 * ell lam * tτ) ≤ Real.exp (3 * ell lam * (T + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htime (by positivity))
  calc
    dist (pcInterp τ U t) (S t x₀) = dist (S t x₀) (piecewiseConstant τ U t) := dist_comm _ _
    _ ≤ (Real.sqrt (τ * tτ) + (tτ - t)) * Real.exp (3 * ell lam * tτ) * slopeR φ x₀ := h
    _ ≤ (Real.sqrt τ * (Real.sqrt (T + 1) + 1)) * Real.exp (3 * ell lam * (T + 1)) *
        slopeR φ x₀ := mul_le_mul_of_nonneg_right
          (mul_le_mul hfac hexp (Real.exp_pos _).le (by positivity)) (slopeR_nonneg _ _)
    _ = _ := by ring

/-- **Theorem `t:patch` (uniform convergence).** From a common finite-slope initial point,
arbitrary choices of exact schemes with vanishing positive steps converge uniformly to the
flow on each bounded time interval `[0,T]`. -/
theorem t_patch_schemes_converge {φ : X → EReal} {lam : ℝ}
    (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam)
    {S : ℝ → X → X} (hS : IsEVIFlow φ lam (closure (dom φ)) S)
    {x₀ : X} (hx₀ : x₀ ∈ dom φ) (hfin : metricSlope φ x₀ < ⊤)
    {ι : Type*} {l : Filter ι} {τ : ι → ℝ} (hτ : Tendsto τ l (𝓝[>] 0))
    {U : ι → ℕ → X} (hU : ∀ i, IsMMScheme φ (τ i) (U i)) (hU0 : ∀ i, U i 0 = x₀)
    (T : ℝ) :
    TendstoUniformlyOn (fun i => pcInterp (τ i) (U i)) (fun t => S t x₀) l (Icc 0 T) := by
  let C := (Real.sqrt (T + 1) + 1) * Real.exp (3 * ell lam * (T + 1)) * slopeR φ x₀
  have hzero := hτ.mono_right nhdsWithin_le_nhds
  have hpos : ∀ᶠ i in l, 0 < τ i := hτ.eventually self_mem_nhdsWithin
  have hscale : Tendsto (fun i => 12 * ell lam * τ i) l (𝓝 0) := by
    simpa using hzero.const_mul (12 * ell lam)
  have herr : Tendsto (fun i => C * Real.sqrt (τ i)) l (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hzero).const_mul C
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hpos, hzero.eventually (Iio_mem_nhds zero_lt_one),
    hscale.eventually (Iio_mem_nhds zero_lt_one), herr.eventually (Iio_mem_nhds hε)]
    with i hi hi₁ his hεi t ht
  rw [dist_comm]
  exact (t_main_scheme_rate hbot hlsc hw hS hx₀ hfin hi (le_of_lt hi₁)
    (le_of_lt his) (hU i) (hU0 i) ht).trans_lt hεi

end CurvatureSign
