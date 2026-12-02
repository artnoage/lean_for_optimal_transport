module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   The estimates for exact minimizing movements under the endpoint form of weak convexity.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec5.Scheme
public import EVIPaper.Sec5.Generation

/-!
# The scheme estimates under the endpoint convexity inequality

The convexity hypothesis of Muratori–Savaré (Def. 2.11) is `MSConvex φ lam`: any two points of
`dom φ` are joined by a geodesic `γ` along which the endpoint inequality
`φ(γ t) ≤ (1-t) φ(γ 0) + t φ(γ 1) - (λ/2) t(1-t) d²(γ 0, γ 1)` holds (`EndpointInequality`).
The scheme estimates of `EVIPaper` are stated for `WeaklyGeodesicallyConvex φ lam`, which asks for
the `λ`-convexity inequality on every subinterval of the geodesic (`IsLamConvexAlong`).

Each of those estimates evaluates the convexity inequality only between the two end points of one
geodesic, at an interior parameter, and possibly along the reversed geodesic. This file proves
them under `MSConvex`.

* `endpointInequality_mono`, `endpointInequality_reverse`, `endpointInequality_mem_dom`,
  `endpointInequality_toReal_le`, `msConvex_mono`: elementary properties.
* `ms_slope_inequality_endpoint`, `ms_step_energy_endpoint`, `ms_step_dist_le_slope_endpoint`,
  `ms_step_slope_mono_endpoint`: the a-priori estimates of a step.
* `IsEAdmissible`, `cp_euler_dir_endpoint`: the Euler–Lagrange inequality.
* `cp_euler_slope_endpoint`: the slope inequality for an `MSConvex` functional.
* `EStanding`, `IsEAdmInterp`: the standing assumptions and the admissible interpolants, with
  `MSConvex` and `EndpointInequality` in place of the subinterval forms; their consequences
  `EStanding.cp_euler_c`, `EStanding.dist_le_M`, `EStanding.cp_eq_telescope`,
  `EStanding.exists_admInterp`.
* `isEAdmissible_of_isAdmissible`, `eStanding_of_standing`, `isEAdmInterp_of_isAdmInterp`: the
  subinterval forms imply the endpoint forms.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology
open EVIPaper.Sec2 EVIPaper.Sec5

variable {X : Type*} [MetricSpace X]

/-! ### The endpoint inequality -/

section Endpoint

variable {φ : X → EReal} {lam lam' : ℝ} {γ : ℝ → X}

/-- Endpoint version of `EVIPaper.Sec2.IsLamConvexAlong.mono`: a smaller constant. -/
theorem endpointInequality_mono (h : EndpointInequality φ lam γ) (hle : lam' ≤ lam) :
    EndpointInequality φ lam' γ := by
  intro h0 h1 t ht
  refine (h h0 h1 t ht).trans (EReal.coe_le_coe_iff.2 ?_)
  have hq : 0 ≤ t * (1 - t) * dist (γ 0) (γ 1) ^ 2 :=
    mul_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (sq_nonneg _)
  have := mul_le_mul_of_nonneg_right hle hq
  linarith

/-- Endpoint version of `EVIPaper.Sec2.IsLamConvexAlong.reverse`: the endpoint inequality holds
along the reversed curve. -/
theorem endpointInequality_reverse (h : EndpointInequality φ lam γ) :
    EndpointInequality φ lam (fun t : ℝ => γ (1 - t)) := by
  intro h0 h1 t ht
  change γ (1 - 0) ∈ dom φ at h0
  change γ (1 - 1) ∈ dom φ at h1
  rw [sub_zero] at h0
  rw [sub_self] at h1
  have key := h h1 h0 (1 - t) (one_sub_mem_unit ht)
  show φ (γ (1 - t)) ≤ (((1 - t) * (φ (γ (1 - 0))).toReal + t * (φ (γ (1 - 1))).toReal
      - lam / 2 * t * (1 - t) * dist (γ (1 - 0)) (γ (1 - 1)) ^ 2 : ℝ) : EReal)
  rw [sub_zero, sub_self, dist_comm (γ 1) (γ 0)]
  refine key.trans_eq ?_
  congr 1
  ring

/-- Endpoint version of `EVIPaper.Sec2.IsLamConvexAlong.mem_dom`. -/
theorem endpointInequality_mem_dom (h : EndpointInequality φ lam γ) (h0 : γ 0 ∈ dom φ)
    (h1 : γ 1 ∈ dom φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ dom φ :=
  lt_of_le_of_lt (h h0 h1 t ht) (EReal.coe_lt_top _)

/-- Endpoint version of `EVIPaper.Sec2.IsLamConvexAlong.toReal_le`: the endpoint inequality in
real numbers. -/
theorem endpointInequality_toReal_le (h : EndpointInequality φ lam γ) (hbot : NeverBot φ)
    (h0 : γ 0 ∈ dom φ) (h1 : γ 1 ∈ dom φ) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (φ (γ θ)).toReal ≤ (1 - θ) * (φ (γ 0)).toReal + θ * (φ (γ 1)).toReal
      - lam / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2 := by
  have hR := EReal.toReal_le_toReal (h h0 h1 θ hθ) (hbot _) (EReal.coe_ne_top _)
  rwa [EReal.toReal_coe] at hR

/-- Endpoint version of `EVIPaper.Sec2.WeaklyGeodesicallyConvex.mono`. -/
theorem msConvex_mono (h : MSConvex φ lam) (hle : lam' ≤ lam) : MSConvex φ lam' :=
  fun x hx y hy =>
    let ⟨γ, hγ, hc⟩ := h x hx y hy
    ⟨γ, hγ, endpointInequality_mono hc hle⟩

end Endpoint

/-! ### The a-priori estimates of a step -/

section Apriori

variable {φ : X → EReal} {lam τ : ℝ}

/-- Endpoint version of `EVIPaper.Sec2.ms_slope_inequality_along`: if `x` has finite slope,
`y ∈ dom φ` and the endpoint inequality holds along one geodesic from `x` to `y`, then
`φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) - (λ/2) d²(x,y)` for `λ ≤ 0`. -/
theorem ms_slope_inequality_endpoint (hbot : NeverBot φ) (hlam : lam ≤ 0) {x y : X}
    (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤) (hy : y ∈ dom φ) {γ : ℝ → X}
    (hγ : IsGeodesicBetween γ x y) (hc : EndpointInequality φ lam γ) :
    (φ x).toReal - (φ y).toReal
      ≤ (metricSlope φ x).toReal * dist x y - lam / 2 * dist x y ^ 2 := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · have hxy : x = y := dist_eq_zero.1 h0.symm
    rw [hxy]
    simp
  have h0d : γ 0 ∈ dom φ := by
    rw [hγ.2.1]
    exact hx
  have h1d : γ 1 ∈ dom φ := by
    rw [hγ.2.2]
    exact hy
  have hd : dist (γ 0) (γ 1) = dist x y := hγ.dist_endpoints
  have hcoe : (((metricSlope φ x).toReal : ℝ) : EReal) = metricSlope φ x :=
    EReal.coe_toReal hfin.ne (lt_of_lt_of_le EReal.bot_lt_zero (metricSlope_nonneg φ x)).ne'
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = -lam := ⟨_, rfl⟩
  have hℓ0 : 0 ≤ ℓ := by linarith
  have key : ((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y
      ≤ (metricSlope φ x).toReal := by
    have h1 : ((((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y : ℝ) : EReal)
        ≤ metricSlope φ x := by
      refine le_metricSlope_of_geodesic hbot hx hγ.1 hγ.2.1 (by rw [hd]; exact hpos) ?_
      intro s hs
      have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
      refine ⟨endpointInequality_mem_dom hc h0d h1d hs', ?_⟩
      have hle := endpointInequality_toReal_le hc hbot h0d h1d hs'
      rw [hd, hγ.2.1, hγ.2.2] at hle
      rw [hd]
      have e : (((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y) * (s * dist x y)
          = s * ((φ x).toReal - (φ y).toReal) - ℓ / 2 * s * dist x y ^ 2 := by
        field_simp
      rw [e]
      have h5 : 0 ≤ ℓ / 2 * s * s * dist x y ^ 2 := by
        have := hs.1
        positivity
      rw [hℓ] at h5 ⊢
      nlinarith
    rw [← hcoe, EReal.coe_le_coe_iff] at h1
    exact h1
  have h2 := mul_le_mul_of_nonneg_right key hpos.le
  have e : (((φ x).toReal - (φ y).toReal) / dist x y - ℓ / 2 * dist x y) * dist x y
      = (φ x).toReal - (φ y).toReal - ℓ / 2 * dist x y ^ 2 := by
    field_simp
  rw [hℓ] at h2 e
  linarith

/-- Endpoint version of `EVIPaper.Sec2.ms_step_energy_along`:
`(1 + λτ/2) d²(x, x')/τ ≤ φ(x) - φ(x')` for an exact step `x'` from `x ∈ dom φ`, when the
endpoint inequality holds along one geodesic from `x'` to `x`. -/
theorem ms_step_energy_endpoint (hbot : NeverBot φ) (hτ : 0 < τ) {x x' : X}
    (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) {γ : ℝ → X} (hγ : IsGeodesicBetween γ x' x)
    (hc : EndpointInequality φ lam γ) :
    (1 + lam * τ / 2) * (dist x x' ^ 2 / τ) ≤ (φ x).toReal - (φ x').toReal := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  have h0d : γ 0 ∈ dom φ := by
    rw [hγ.2.1]
    exact hx'
  have h1d : γ 1 ∈ dom φ := by
    rw [hγ.2.2]
    exact hx
  have hd : dist (γ 0) (γ 1) = dist x x' := by rw [hγ.2.1, hγ.2.2, dist_comm]
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (2 - s) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - s) * dist x x' ^ 2
        ≤ (φ x).toReal - (φ x').toReal := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
    have hs0 : 0 < s := hs.1
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hsd := endpointInequality_mem_dom hc h0d h1d hs'
    have hmin := hstep.toReal_le hbot hx' hsd
    have hle := endpointInequality_toReal_le hc hbot h0d h1d hs'
    have hdist : dist x (γ s) = (1 - s) * dist x x' := by
      have h := hγ.1.dist_one_right hs'
      rw [hd] at h
      rw [hγ.2.2] at h
      rw [dist_comm]
      exact h
    rw [hd, hγ.2.1, hγ.2.2] at hle
    rw [hdist] at hmin
    have e1 : ((1 - s) * dist x x') ^ 2 / (2 * τ) = (1 - s) ^ 2 * (dist x x' ^ 2 / (2 * τ)) := by
      ring
    rw [e1] at hmin
    generalize dist x x' ^ 2 / (2 * τ) = K at *
    generalize dist x x' ^ 2 = d2 at *
    generalize (φ x').toReal = a' at *
    generalize (φ (γ s)).toReal = b at *
    generalize (φ x).toReal = a at *
    have h3 : s * ((2 - s) * K + lam / 2 * (1 - s) * d2 - (a - a')) ≤ 0 := by nlinarith
    by_contra hcon
    have := mul_pos hs0 (sub_pos.2 (not_le.1 hcon))
    nlinarith
  have htend : Tendsto (fun s : ℝ => (2 - s) * (dist x x' ^ 2 / (2 * τ))
      + lam / 2 * (1 - s) * dist x x' ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 ((2 - 0) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - 0) * dist x x' ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  have h := le_of_tendsto htend hev
  have e : (2 - 0) * (dist x x' ^ 2 / (2 * τ)) + lam / 2 * (1 - 0) * dist x x' ^ 2
      = (1 + lam * τ / 2) * (dist x x' ^ 2 / τ) := by
    field_simp
    ring
  rw [e] at h
  exact h

/-- Endpoint version of `EVIPaper.Sec2.ms_step_dist_le_slope_along`, for `λ ≤ 0`:
`(1 + λτ) d(x, x')/τ ≤ |∂φ|(x)` for an exact step `x'` from a point `x` of finite slope, when
the endpoint inequality holds along one geodesic from `x` to `x'`. -/
theorem ms_step_dist_le_slope_endpoint (hbot : NeverBot φ) (hlam : lam ≤ 0) (hτ : 0 < τ)
    {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤)
    {γ : ℝ → X} (hγ : IsGeodesicBetween γ x x') (hcv : EndpointInequality φ lam γ) :
    (1 + lam * τ) * (dist x x' / τ) ≤ (metricSlope φ x).toReal := by
  have hc := ms_step_energy_endpoint hbot hτ hstep hx hγ.reverse (endpointInequality_reverse hcv)
  have hb := ms_slope_inequality_endpoint hbot hlam hx hfin (hstep.mem_dom hτ hx) hγ hcv
  have hς : 0 ≤ (metricSlope φ x).toReal := EReal.toReal_nonneg (metricSlope_nonneg φ x)
  have hd0 : 0 ≤ dist x x' := dist_nonneg
  generalize (metricSlope φ x).toReal = ς at *
  generalize dist x x' = d at *
  rcases eq_or_lt_of_le hd0 with h0 | hpos
  · rw [← h0]
    simpa using hς
  · have h1 : d * ((1 + lam * τ) * (d / τ)) ≤ d * ς := by
      have e : d * ((1 + lam * τ) * (d / τ))
          = (1 + lam * τ / 2) * (d ^ 2 / τ) + lam / 2 * d ^ 2 := by
        field_simp
        ring
      rw [e]
      linarith
    exact le_of_mul_le_mul_left h1 hpos

/-- Endpoint version of `EVIPaper.Sec2.ms_step_slope_mono_along`, for `λ ≤ 0` and `λτ ≥ -1`:
`(1 + λτ) |∂φ|(x') ≤ |∂φ|(x)`, when the endpoint inequality holds along one geodesic from `x`
to `x'`. -/
theorem ms_step_slope_mono_endpoint (hbot : NeverBot φ) (hlam : lam ≤ 0) (hτ : 0 < τ)
    (hq : 0 ≤ 1 + lam * τ) {x x' : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ)
    (hfin : metricSlope φ x < ⊤) {γ : ℝ → X} (hγ : IsGeodesicBetween γ x x')
    (hcv : EndpointInequality φ lam γ) :
    (1 + lam * τ) * (metricSlope φ x').toReal ≤ (metricSlope φ x).toReal :=
  (mul_le_mul_of_nonneg_left (ms_step_slope_toReal_le hbot hτ hstep hx) hq).trans
    (ms_step_dist_le_slope_endpoint hbot hlam hτ hstep hx hfin hγ hcv)

end Apriori

/-! ### Admissible geodesics and the Euler–Lagrange inequality -/

/-- Endpoint version of `EVIPaper.Sec5.IsAdmissible`: a geodesic joining two points of `dom φ`
along which the endpoint inequality with constant `-ℓ` holds. -/
def IsEAdmissible (φ : X → EReal) (ℓ : ℝ) (γ : ℝ → X) : Prop :=
  IsGeodesic γ ∧ γ 0 ∈ dom φ ∧ γ 1 ∈ dom φ ∧ EndpointInequality φ (-ℓ) γ

/-- An admissible geodesic is admissible in the endpoint sense. -/
theorem isEAdmissible_of_isAdmissible {φ : X → EReal} {ℓ : ℝ} {γ : ℝ → X}
    (h : IsAdmissible φ ℓ γ) : IsEAdmissible φ ℓ γ :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.endpointInequality⟩

namespace IsEAdmissible

variable {φ : X → EReal} {ℓ : ℝ} {γ : ℝ → X}

/-- Endpoint version of `EVIPaper.Sec5.IsAdmissible.mem_dom`. -/
theorem mem_dom (h : IsEAdmissible φ ℓ γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ dom φ :=
  endpointInequality_mem_dom h.2.2.2 h.2.1 h.2.2.1 ht

/-- Endpoint version of `EVIPaper.Sec5.IsAdmissible.toReal_le`:
`φ(γ θ) ≤ (1-θ) φ(γ 0) + θ φ(γ 1) + (ℓ/2) θ(1-θ) d²`. -/
theorem toReal_le (h : IsEAdmissible φ ℓ γ) (hbot : NeverBot φ) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) :
    (φ (γ θ)).toReal ≤ (1 - θ) * (φ (γ 0)).toReal + θ * (φ (γ 1)).toReal
      + ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2 := by
  have hR := endpointInequality_toReal_le h.2.2.2 hbot h.2.1 h.2.2.1 hθ
  have e : -ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2
      = -(ℓ / 2 * θ * (1 - θ) * dist (γ 0) (γ 1) ^ 2) := by ring
  linarith

end IsEAdmissible

/-- Endpoint version of `EVIPaper.Sec5.cp_euler_dir`, the Euler–Lagrange inequality in the
direction of `v`: `x'` is an exact step from `x`, `γb` a geodesic from `x'` back to `x`, and `γv`
a geodesic from `x'` to `v` that is admissible in the endpoint sense. Then
`(1/τ) ⟨γb, γv⟩_up - (ℓ/2) d²(x', v) + φ(x') ≤ φ(v)`. -/
theorem cp_euler_dir_endpoint {φ : X → EReal} {ℓ τ : ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hτ : 0 < τ) {x x' v : X} (hstep : IsMMStep φ τ x x') (hx : x ∈ dom φ) {γb γv : ℝ → X}
    (hb : IsGeodesicBetween γb x' x) (hγv : IsGeodesicBetween γv x' v)
    (hadm : IsEAdmissible φ ℓ γv) :
    1 / τ * upProd γb γv - ℓ / 2 * dist x' v ^ 2 + (φ x').toReal ≤ (φ v).toReal := by
  have hx' : x' ∈ dom φ := hstep.mem_dom hτ hx
  have hd : dist (γv 0) (γv 1) = dist x' v := hγv.dist_endpoints
  have hηb : IsGeodesicBetween γb (γv 0) x := by rw [hγv.2.1]; exact hb
  have key : ∀ ε : ℝ, 0 < ε →
      1 / τ * upProd γb γv - ℓ / 2 * dist x' v ^ 2 + (φ x').toReal ≤ (φ v).toReal + ε := by
    intro ε hε
    have hfv := cp_firstvar_eventually hγv.1 hηb (mul_pos hτ hε)
    obtain ⟨s, hq, hs⟩ := (hfv.and (Ioc_mem_nhdsGT zero_lt_one)).exists
    have hs0 : 0 < s := hs.1
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2⟩
    have hsd := hadm.mem_dom hs'
    have hmin := mmStep_toReal_le hstep hbot hx' hsd
    have hle := hadm.toReal_le hbot hs'
    rw [hd, hγv.2.1, hγv.2.2] at hle
    rw [hγv.2.1, upProd_comm γv γb, div_le_iff₀ (by positivity)] at hq
    rw [dist_comm x (γv s), dist_comm x x'] at hmin
    have hr2 : 0 ≤ dist x' v ^ 2 := sq_nonneg _
    have h1 : (φ x').toReal - (φ (γv s)).toReal
        ≤ (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ) := by
      have e : dist (γv s) x ^ 2 / (2 * τ) - dist x' x ^ 2 / (2 * τ)
          = (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ) := by ring
      linarith
    have h2 : (dist (γv s) x ^ 2 - dist x' x ^ 2) / (2 * τ)
        ≤ (-upProd γb γv + τ * ε) * (2 * s) / (2 * τ) :=
      div_le_div_of_nonneg_right hq (by positivity)
    have e2 : (-upProd γb γv + τ * ε) * (2 * s) / (2 * τ)
        = s * (-(1 / τ * upProd γb γv) + ε) := by
      field_simp
    rw [e2] at h2
    generalize 1 / τ * upProd γb γv = A at *
    generalize (φ x').toReal = a' at *
    generalize (φ (γv s)).toReal = b at *
    generalize (φ v).toReal = w at *
    generalize dist x' v ^ 2 = r2 at *
    have h3 : s * (A - ℓ / 2 * (1 - s) * r2 + a' - w - ε) ≤ 0 := by nlinarith
    have h4 : A - ℓ / 2 * (1 - s) * r2 + a' - w - ε ≤ 0 := by
      by_contra hcon
      have := mul_pos hs0 (not_le.1 hcon)
      linarith
    have h5 : 0 ≤ ℓ / 2 * s * r2 := by positivity
    nlinarith
  exact le_of_forall_pos_le_add key

/-- Endpoint version of `EVIPaper.Sec5.cp_euler_slope`: for `x ∈ dom φ` of finite slope and
`y ∈ dom φ`, `φ(x) - φ(y) ≤ |∂φ|(x) d(x,y) + (ℓ/2) d²(x,y)`. -/
theorem cp_euler_slope_endpoint {φ : X → EReal} {ℓ : ℝ} (hbot : NeverBot φ) (hℓ : 0 ≤ ℓ)
    (hw : MSConvex φ (-ℓ)) {x y : X} (hx : x ∈ dom φ) (hfin : metricSlope φ x < ⊤)
    (hy : y ∈ dom φ) :
    (φ x).toReal - (φ y).toReal ≤ slopeR φ x * dist x y + ℓ / 2 * dist x y ^ 2 := by
  obtain ⟨γ, hγ, hc⟩ := hw x hx y hy
  have h := ms_slope_inequality_endpoint hbot (by linarith : -ℓ ≤ 0) hx hfin hy hγ hc
  have e : (metricSlope φ x).toReal * dist x y - -ℓ / 2 * dist x y ^ 2
      = slopeR φ x * dist x y + ℓ / 2 * dist x y ^ 2 := by
    unfold slopeR
    ring
  rw [e] at h
  exact h

/-! ### The standing assumptions -/

/-- Endpoint version of `EVIPaper.Sec5.Standing`, for a number `ℓ ≥ 0`: `φ : X → (-∞,∞]` is
`(-ℓ)`-convex in the sense of `MSConvex`, `0 < τ ≤ 1`, `ℓτ ≤ ½`, the points `U 0, …, U N` form
an exact scheme, and `|∂φ|(U 0) < ∞`. -/
structure EStanding (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) : Prop where
  /-- `φ > -∞`. -/
  neverBot : NeverBot φ
  /-- `ℓ ≥ 0`. -/
  ell_nonneg : 0 ≤ ℓ
  /-- `(-ℓ)`-convexity in the endpoint form. -/
  weak : MSConvex φ (-ℓ)
  /-- `τ > 0`. -/
  tau_pos : 0 < τ
  /-- `τ ≤ 1`. -/
  tau_le_one : τ ≤ 1
  /-- `ℓτ ≤ ½`. -/
  small : ℓ * τ ≤ 1 / 2
  /-- The scheme. -/
  scheme : IsMMSchemeUpTo φ τ N U
  /-- Finite initial slope. -/
  slope_fin : metricSlope φ (U 0) < ⊤

/-- The standing assumptions give their endpoint versions. -/
theorem eStanding_of_standing {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    (h : Standing φ ℓ τ N U) : EStanding φ ℓ τ N U :=
  ⟨h.neverBot, h.ell_nonneg, msConvex_of_weak h.weak, h.tau_pos, h.tau_le_one, h.small,
    h.scheme, h.slope_fin⟩

/-- Endpoint version of `EVIPaper.Sec5.Standing.of_weak`: the standing assumptions for
`ℓ = -min{λ,0}` from `MSConvex φ lam`. -/
theorem EStanding.of_ms {φ : X → EReal} {lam τ : ℝ} {N : ℕ} {U : ℕ → X} (hbot : NeverBot φ)
    (hw : MSConvex φ lam) (hτ : 0 < τ) (hτ1 : τ ≤ 1) (hsmall : ell lam * τ ≤ 1 / 2)
    (hsch : IsMMSchemeUpTo φ τ N U) (hfin : metricSlope φ (U 0) < ⊤) :
    EStanding φ (ell lam) τ N U :=
  ⟨hbot, EVIPaper.Sec5.ell_nonneg lam, msConvex_mono hw (neg_ell_le lam), hτ, hτ1, hsmall, hsch,
    hfin⟩

namespace EStanding

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}

theorem half_le (h : EStanding φ ℓ τ N U) : 1 / 2 ≤ 1 - ℓ * τ := by linarith [h.small]

theorem mem_dom (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n ≤ N) : U n ∈ dom φ :=
  h.scheme.mem_dom h.tau_pos n hn

/-- After the first step all slopes are finite. -/
theorem slope_fin_all (h : EStanding φ ℓ τ N U) :
    ∀ n : ℕ, n ≤ N → metricSlope φ (U n) < ⊤ := by
  intro n
  cases n with
  | zero => exact fun _ => h.slope_fin
  | succ n =>
    exact fun hn => lt_of_le_of_lt (cp_euler_slope_step h.neverBot h.tau_pos
      (h.scheme.step n hn) (h.mem_dom (Nat.le_of_succ_le hn))) (EReal.coe_lt_top _)

/-- Endpoint version of `EVIPaper.Sec5.Standing.cp_euler_c`:
`(1/τ - ℓ/2) d²(U n, U (n+1)) ≤ φ(U n) - φ(U (n+1))`. -/
theorem cp_euler_c (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2
      ≤ (φ (U n)).toReal - (φ (U (n + 1))).toReal := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U (n + 1)) (h.mem_dom hn) (U n) (h.mem_dom hn.le)
  have h1 := ms_step_energy_endpoint h.neverBot h.tau_pos (h.scheme.step n hn)
    (h.mem_dom hn.le) hγ hc
  have hτ1 : τ * τ⁻¹ = 1 := mul_inv_cancel₀ h.tau_pos.ne'
  have e : (1 + -ℓ * τ / 2) * (dist (U n) (U (n + 1)) ^ 2 / τ)
      = (1 / τ - ℓ / 2) * dist (U n) (U (n + 1)) ^ 2 := by
    linear_combination (-(ℓ / 2 * dist (U n) (U (n + 1)) ^ 2)) * hτ1
  rw [e] at h1
  exact h1

/-- Endpoint version of `EVIPaper.Sec5.Standing.cp_euler_d2`: `(1-ℓτ) d_{n+1}/τ ≤ ς_n`. -/
theorem cp_euler_d2 (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U n) (h.mem_dom hn.le) (U (n + 1)) (h.mem_dom hn)
  have h1 := ms_step_dist_le_slope_endpoint h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (h.scheme.step n hn) (h.mem_dom hn.le) (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (dist (U n) (U (n + 1)) / τ)
      = (1 - ℓ * τ) * dist (U n) (U (n + 1)) / τ := by ring
  rw [e] at h1
  exact h1

/-- Endpoint version of `EVIPaper.Sec5.Standing.cp_euler_d3`: `(1-ℓτ) ς_{n+1} ≤ ς_n`. -/
theorem cp_euler_d3 (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) * slopeR φ (U (n + 1)) ≤ slopeR φ (U n) := by
  obtain ⟨γ, hγ, hc⟩ := h.weak (U n) (h.mem_dom hn.le) (U (n + 1)) (h.mem_dom hn)
  have h1 := ms_step_slope_mono_endpoint h.neverBot (by linarith [h.ell_nonneg] : -ℓ ≤ 0)
    h.tau_pos (by linarith [h.half_le] : 0 ≤ 1 + -ℓ * τ) (h.scheme.step n hn) (h.mem_dom hn.le)
    (h.slope_fin_all n hn.le) hγ hc
  have e : (1 + -ℓ * τ) * (metricSlope φ (U (n + 1))).toReal
      = (1 - ℓ * τ) * slopeR φ (U (n + 1)) := by
    unfold slopeR
    ring
  rw [e] at h1
  exact h1

/-- Endpoint version of `EVIPaper.Sec5.StandingOn.slope_pow`. -/
theorem slope_pow (h : EStanding φ ℓ τ N U) :
    ∀ n : ℕ, n ≤ N → (1 - ℓ * τ) ^ n * slopeR φ (U n) ≤ slopeR φ (U 0) := by
  intro n
  induction n with
  | zero => exact fun _ => by simp
  | succ n ih =>
    intro hn
    have h1 := h.cp_euler_d3 (n := n) hn
    have hp : 0 ≤ (1 - ℓ * τ) ^ n := pow_nonneg (by linarith [h.half_le]) n
    have h2 := mul_le_mul_of_nonneg_left h1 hp
    have h3 := ih (Nat.le_of_succ_le hn)
    rw [pow_succ, mul_assoc]
    linarith

/-- Endpoint version of `EVIPaper.Sec5.StandingOn.dist_pow`. -/
theorem dist_pow (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    (1 - ℓ * τ) ^ (n + 1) * dist (U n) (U (n + 1)) ≤ τ * slopeR φ (U 0) := by
  have h1 := h.cp_euler_d2 hn
  rw [div_le_iff₀ h.tau_pos] at h1
  have hp : 0 ≤ (1 - ℓ * τ) ^ n := pow_nonneg (by linarith [h.half_le]) n
  have h2 := mul_le_mul_of_nonneg_left h1 hp
  have h3 := mul_le_mul_of_nonneg_left (h.slope_pow n hn.le) h.tau_pos.le
  rw [pow_succ, mul_assoc]
  nlinarith

/-- Endpoint version of `EVIPaper.Sec5.Standing.one_le_pow_mul_exp`. -/
theorem one_le_pow_mul_exp (h : EStanding φ ℓ τ N U) (n : ℕ) :
    1 ≤ (1 - ℓ * τ) ^ n * Real.exp (2 * ℓ * ((n : ℝ) * τ)) := by
  have h0 := one_le_one_sub_pow_mul_exp_pow (mul_nonneg h.ell_nonneg h.tau_pos.le) h.small n
  have e : Real.exp (2 * ℓ * ((n : ℝ) * τ)) = Real.exp (2 * (ℓ * τ)) ^ n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [e]
  exact h0

/-- Endpoint version of `EVIPaper.Sec5.StandingOn.dist_le_exp`:
`d_{n+1} ≤ τ e^{2ℓ(n+1)τ} ς_0`. -/
theorem dist_le_exp (h : EStanding φ ℓ τ N U) {n : ℕ} (hn : n < N) :
    dist (U n) (U (n + 1))
      ≤ τ * Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) * slopeR φ (U 0) := by
  have h1 := h.dist_pow hn
  have h2 := h.one_le_pow_mul_exp (n + 1)
  have hd0 : 0 ≤ dist (U n) (U (n + 1)) := dist_nonneg
  have hE : 0 ≤ Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) := (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left h2 hd0
  have h4 := mul_le_mul_of_nonneg_right h1 hE
  nlinarith

/-- Endpoint version of `EVIPaper.Sec5.StandingOn.dist_le_M`: on a bounded time interval the
steps are at most `τ M`, `M = e^{2ℓ(T+1)} ς_0`. -/
theorem dist_le_M (h : EStanding φ ℓ τ N U) {T : ℝ} {n : ℕ} (hn : n < N)
    (hnT : ((n + 1 : ℕ) : ℝ) * τ ≤ T + 1) :
    dist (U n) (U (n + 1)) ≤ τ * (Real.exp (2 * ℓ * (T + 1)) * slopeR φ (U 0)) := by
  have h1 := h.dist_le_exp hn
  have he : Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ)) ≤ Real.exp (2 * ℓ * (T + 1)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hnT (by linarith [h.ell_nonneg]))
  have h2 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right he (slopeR_nonneg φ (U 0))) h.tau_pos.le
  linarith [mul_assoc τ (Real.exp (2 * ℓ * (((n + 1 : ℕ) : ℝ) * τ))) (slopeR φ (U 0))]

end EStanding

/-! ### Admissible interpolants -/

/-- Endpoint version of `EVIPaper.Sec5.IsAdmInterp`: `fwd n` is a geodesic from `U n` to
`U (n+1)` along which the endpoint inequality with constant `-ℓ` holds, for `n < N`, and
`u ((n+θ)τ) = fwd n θ` for `θ ∈ [0,1]`. -/
structure IsEAdmInterp (φ : X → EReal) (ℓ τ : ℝ) (N : ℕ) (U : ℕ → X) (fwd : ℕ → ℝ → X)
    (u : ℝ → X) : Prop where
  /-- `fwd n` joins `U n` and `U (n+1)`. -/
  between : ∀ n : ℕ, n < N → IsGeodesicBetween (fwd n) (U n) (U (n + 1))
  /-- The endpoint inequality with constant `-ℓ` holds along `fwd n`. -/
  convex : ∀ n : ℕ, n < N → EndpointInequality φ (-ℓ) (fwd n)
  /-- `u` runs along `fwd n` on `[nτ, (n+1)τ]`. -/
  eq : ∀ n : ℕ, n < N → ∀ θ ∈ Icc (0 : ℝ) 1, u ((n + θ) * τ) = fwd n θ

/-- Admissible interpolants are admissible in the endpoint sense. -/
theorem isEAdmInterp_of_isAdmInterp {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    {fwd : ℕ → ℝ → X} {u : ℝ → X} (hI : IsAdmInterp φ ℓ τ N U fwd u) :
    IsEAdmInterp φ ℓ τ N U fwd u :=
  ⟨hI.between, fun n hn => (hI.convex n hn).endpointInequality, hI.eq⟩

/-- Endpoint version of `EVIPaper.Sec5.IsAdmInterp.backChoice`: the reversed forward geodesics
are a choice of back geodesics. -/
theorem IsEAdmInterp.backChoice {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X}
    {fwd : ℕ → ℝ → X} {u : ℝ → X} (hI : IsEAdmInterp φ ℓ τ N U fwd u) :
    IsBackChoice N U (fun n t => fwd (n - 1) (1 - t)) := by
  intro n hn
  have h := (hI.between n (Nat.lt_of_succ_lt hn)).reverse
  simpa using h

namespace EStanding

variable {φ : X → EReal} {ℓ τ : ℝ} {N : ℕ} {U : ℕ → X} {fwd back : ℕ → ℝ → X} {u : ℝ → X}

/-- Endpoint version of `EVIPaper.Sec5.StandingOn.admissible_fwd`. -/
theorem admissible_fwd (h : EStanding φ ℓ τ N U) (hI : IsEAdmInterp φ ℓ τ N U fwd u) {n : ℕ}
    (hn : n < N) : IsEAdmissible φ ℓ (fwd n) := by
  have hf := hI.between n hn
  exact ⟨hf.1, by rw [hf.2.1]; exact h.mem_dom hn.le, by rw [hf.2.2]; exact h.mem_dom hn,
    hI.convex n hn⟩

/-- Endpoint version of `EVIPaper.Sec5.Standing.cp_eq_telescope`:
`D_n ≤ d_n² - d_{n+1}² + 2ℓτ d_{n+1}²` (here the index is `n+1`). -/
theorem cp_eq_telescope (h : EStanding φ ℓ τ N U) (hI : IsEAdmInterp φ ℓ τ N U fwd u)
    (hB : IsBackChoice N U back) {n : ℕ} (hn : n + 1 < N) :
    Dseq fwd back (n + 1)
      ≤ dseq U (n + 1) ^ 2 - dseq U (n + 2) ^ 2 + 2 * ℓ * τ * dseq U (n + 2) ^ 2 := by
  have hb := hB n hn
  have hf := hI.between (n + 1) hn
  have hadm := h.admissible_fwd hI hn
  have hτ := h.tau_pos
  have hdir := cp_euler_dir_endpoint h.neverBot h.ell_nonneg hτ
    (h.scheme.step n (Nat.lt_of_succ_lt hn)) (h.mem_dom (Nat.le_of_succ_le hn.le)) hb hf hadm
  have hen := h.cp_euler_c hn
  have e1 : dseq U (n + 2) = dist (U (n + 1)) (U (n + 1 + 1)) := dseq_succ U (n + 1)
  unfold Dseq DeltaSq
  rw [hb.2.1, hb.2.2, hf.2.1, hf.2.2, dseq_succ, e1, dist_comm (U (n + 1)) (U n)]
  have i1 : τ * (1 / τ * upProd (back (n + 1)) (fwd (n + 1)))
      = upProd (back (n + 1)) (fwd (n + 1)) := by
    field_simp
  have i2 : τ * ((1 / τ - ℓ / 2) * dist (U (n + 1)) (U (n + 1 + 1)) ^ 2)
      = dist (U (n + 1)) (U (n + 1 + 1)) ^ 2
        - τ * (ℓ / 2) * dist (U (n + 1)) (U (n + 1 + 1)) ^ 2 := by
    field_simp
  have m1 := mul_le_mul_of_nonneg_left hdir hτ.le
  have m2 := mul_le_mul_of_nonneg_left hen hτ.le
  rw [i2] at m2
  nlinarith

/-- Endpoint version of `EVIPaper.Sec5.Standing.exists_admInterp`: admissible interpolants
exist. -/
theorem exists_admInterp (h : EStanding φ ℓ τ N U) :
    ∃ (fwd : ℕ → ℝ → X) (u : ℝ → X), IsEAdmInterp φ ℓ τ N U fwd u := by
  classical
  have hex : ∀ n : ℕ, ∃ γ : ℝ → X, γ 0 = U n ∧
      (n < N → IsGeodesicBetween γ (U n) (U (n + 1)) ∧ EndpointInequality φ (-ℓ) γ) := by
    intro n
    by_cases hn : n < N
    · obtain ⟨γ, hγ, hc⟩ := h.weak (U n) (h.mem_dom hn.le) (U (n + 1)) (h.mem_dom hn)
      exact ⟨γ, hγ.2.1, fun _ => ⟨hγ, hc⟩⟩
    · exact ⟨fun _ => U n, rfl, fun hn' => absurd hn' hn⟩
  choose fwd hfwd0 hfwd using hex
  refine ⟨fwd, fun t => fwd ⌊t / τ⌋₊ (t / τ - ⌊t / τ⌋₊), ?_⟩
  refine ⟨fun n hn => (hfwd n hn).1, fun n hn => (hfwd n hn).2, ?_⟩
  intro n hn θ hθ
  have hτ := h.tau_pos
  have e : ((n : ℝ) + θ) * τ / τ = n + θ := by field_simp
  show fwd ⌊((n : ℝ) + θ) * τ / τ⌋₊ (((n : ℝ) + θ) * τ / τ - ⌊((n : ℝ) + θ) * τ / τ⌋₊)
    = fwd n θ
  rw [e]
  rcases eq_or_lt_of_le hθ.2 with h1 | hlt
  · rw [h1]
    have hfl : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
      have : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hfl]
    have e2 : (n : ℝ) + 1 - ((n + 1 : ℕ) : ℝ) = 0 := by push_cast; ring
    rw [e2, hfwd0 (n + 1), (hfwd n hn).1.2.2]
  · have hfl : ⌊(n : ℝ) + θ⌋₊ = n := by
      rw [Nat.floor_eq_iff (by linarith [hθ.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])]
      exact ⟨by linarith [hθ.1], by linarith⟩
    rw [hfl]
    congr 1
    ring

end EStanding

end MetricFlows
