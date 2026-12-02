module

/- Part of the shared library `MetricFlows` (first written for the CurvatureSign project):
   A solution on every `[0, T']` with `T' < T` has a limit at `T` and extends to `[0, T]`.
   Written by claude (Anthropic) under the direction of Vaios Laschos. -/

public import MetricFlows.LocalUpTo

/-!
# Extension of a solution to the end of its time interval

Tools for the locality theorem `evi_flow_of_local`.

* `exists_quadratic_lower_bound`: a lower semicontinuous functional, never `-∞`, that is
  `λ`-convex in the
  sense of `MSConvex` (the endpoint inequality along one geodesic between any two points of its
  domain) satisfies `φ(z) ≥ -A - B d²(z, x₀)` for every `x₀ ∈ dom φ`. Lower semicontinuity
  bounds `φ` from below on a ball `B(x₀, ρ)`; for `z` outside the ball, convexity along a
  geodesic from `x₀` to `z` at the point at distance `ρ/2` from `x₀` gives
  `φ(z) ≥ φ(x₀) - 2 d/ρ - (|λ|/2) d²`, `d = d(z, x₀)`.
* `IsEVISolutionUpTo.dist_sq_le`: along a solution on `[0, T]` started at `x₀`, the EVI for the
  observer `x₀` and the quadratic lower bound give
  `½d²(u b, x₀) - ½d²(u a, x₀) ≤ (b - a) C₁ + (B + |λ|/2) ∫_a^b d²(u r, x₀) dr`, and Gronwall's
  inequality gives `d²(u t, x₀) ≤ 2 e^{c t} C₁ / c`.
* `IsEVISolutionUpTo.dist_sq_sub_le`: the EVI for the observer `u s`, the energy bound
  `φ(u s) ≤ φ(x₀)` and the lower bound give `½d²(u t, u s) ≤ (t - s) C₂`.
* `exists_upTo_of_forall_lt`: in a complete space, a curve that is a solution on every
  `[0, T']`, `T' < T`, is uniformly continuous on `[0, T)` by the previous estimate, so it has a
  limit `y` at `T`. By lower semicontinuity `φ(y) ≤ φ(u t)` for `t < T`, so `y ∈ dom φ`, and the
  curve with the value `y` at `T` is a solution on `[0, T]`.
-/

@[expose] public section

namespace MetricFlows

open Set Filter Topology MeasureTheory
open EVIPaper.Sec2 EVIPaper.Sec5

section QuadraticBound

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- **Quadratic lower bound** for a lower semicontinuous functional that is `λ`-convex in the
sense of `MSConvex`. -/
theorem exists_quadratic_lower_bound (hbot : NeverBot φ) (hlsc : LowerSemicontinuous φ)
    (hw : MSConvex φ lam) {x₀ : X} (hx₀ : x₀ ∈ dom φ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ |(φ x₀).toReal| ≤ A ∧
      ∀ z : X, ((-A - B * dist z x₀ ^ 2 : ℝ) : EReal) ≤ φ z := by
  set f₀ : ℝ := (φ x₀).toReal with hf₀
  have hφx₀ : ((f₀ : ℝ) : EReal) = φ x₀ := coe_toReal_of_mem_dom hbot hx₀
  have hlt : (((f₀ - 1 : ℝ)) : EReal) < φ x₀ := by
    rw [← hφx₀]
    exact EReal.coe_lt_coe_iff.2 (by linarith)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hlsc x₀ _ hlt)
  set k : ℝ := 1 / ρ with hk
  have hkρ : k * ρ = 1 := by
    rw [hk]
    field_simp
  have hk0 : 0 < k := by
    rw [hk]
    positivity
  refine ⟨|f₀| + 1, k ^ 2 + |lam| / 2, by positivity, by positivity, by linarith, fun z => ?_⟩
  by_cases hz : z ∈ dom φ
  swap
  · have htop : φ z = ⊤ := by
      by_contra h
      exact hz (lt_top_iff_ne_top.2 h)
    rw [htop]
    exact le_top
  set d : ℝ := dist z x₀ with hd
  have hd0 : 0 ≤ d := dist_nonneg
  rw [← coe_toReal_of_mem_dom hbot hz]
  apply EReal.coe_le_coe_iff.2
  set fz : ℝ := (φ z).toReal with hfz
  have hsq : 0 ≤ |lam| / 2 * d ^ 2 := by positivity
  have hsq2 : 0 ≤ k ^ 2 * d ^ 2 := by positivity
  by_cases hdρ : d < ρ
  · have h1 : ((f₀ - 1 : ℝ) : EReal) < φ z := hball (show dist z x₀ < ρ from hdρ)
    rw [← coe_toReal_of_mem_dom hbot hz] at h1
    have h2 : f₀ - 1 < fz := EReal.coe_lt_coe_iff.1 h1
    have h3 : -|f₀| ≤ f₀ := neg_abs_le f₀
    nlinarith
  · push Not at hdρ
    have hdpos : 0 < d := lt_of_lt_of_le hρ hdρ
    obtain ⟨γ, hγ, hend⟩ := hw x₀ hx₀ z hz
    set θ : ℝ := ρ / (2 * d) with hθ
    have hθ0 : 0 < θ := by positivity
    have hθd : θ * (2 * d) = ρ := by
      rw [hθ]
      field_simp
    have hθ1 : θ ≤ 1 := by nlinarith
    have hθmem : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ0.le, hθ1⟩
    have hγd : dist (γ 0) (γ 1) = d := by rw [hγ.2.1, hγ.2.2, dist_comm, hd]
    have hdist : dist (γ θ) x₀ = θ * d := by
      have := hγ.1.dist_zero_left hθmem
      rw [hγd, hγ.2.1] at this
      rw [dist_comm, this]
    have hnear : dist (γ θ) x₀ < ρ := by
      rw [hdist]
      nlinarith
    have h1 : ((f₀ - 1 : ℝ) : EReal) < φ (γ θ) := hball hnear
    have h2 := hend (by rw [hγ.2.1]; exact hx₀) (by rw [hγ.2.2]; exact hz) θ hθmem
    rw [hγd, hγ.2.1, hγ.2.2] at h2
    have h3 := lt_of_lt_of_le h1 h2
    have h4 : f₀ - 1 < (1 - θ) * f₀ + θ * fz - lam / 2 * θ * (1 - θ) * d ^ 2 :=
      EReal.coe_lt_coe_iff.1 h3
    -- multiply by `2 d k = 1 / θ`
    have hm : θ * (2 * d * k) = 1 := by
      have : θ * (2 * d * k) = (θ * (2 * d)) * k := by ring
      rw [this, hθd, mul_comm, hkρ]
    have h5 := mul_lt_mul_of_pos_right h4 (by positivity : (0 : ℝ) < 2 * d * k)
    have e : ((1 - θ) * f₀ + θ * fz - lam / 2 * θ * (1 - θ) * d ^ 2) * (2 * d * k)
        = (2 * d * k) * f₀ - f₀ + fz - lam / 2 * (1 - θ) * d ^ 2 := by
      have : ((1 - θ) * f₀ + θ * fz - lam / 2 * θ * (1 - θ) * d ^ 2) * (2 * d * k)
          = (2 * d * k) * f₀ - (θ * (2 * d * k)) * f₀ + (θ * (2 * d * k)) * fz
            - lam / 2 * (θ * (2 * d * k)) * (1 - θ) * d ^ 2 := by ring
      rw [this, hm]
      ring
    rw [e] at h5
    -- `fz ≥ f₀ - 2 d k - (|λ|/2) d²`
    have h6 : -(|lam| / 2 * d ^ 2) ≤ lam / 2 * (1 - θ) * d ^ 2 := by
      have hb : 0 ≤ (1 - θ) * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have a1 : -|lam| * ((1 - θ) * d ^ 2) ≤ lam * ((1 - θ) * d ^ 2) :=
        mul_le_mul_of_nonneg_right (neg_abs_le lam) hb
      have a2 : 0 ≤ |lam| * (θ * d ^ 2) := by positivity
      have e1 : lam / 2 * (1 - θ) * d ^ 2 = lam * ((1 - θ) * d ^ 2) / 2 := by ring
      have e2 : -|lam| * ((1 - θ) * d ^ 2) = -(|lam| * d ^ 2) + |lam| * (θ * d ^ 2) := by ring
      rw [e1]
      linarith
    have h7 : 2 * d * k ≤ 1 + k ^ 2 * d ^ 2 := by nlinarith [sq_nonneg (k * d - 1)]
    have h8 : -|f₀| ≤ f₀ := neg_abs_le f₀
    have e2 : (f₀ - 1) * (2 * d * k) = 2 * d * k * f₀ - 2 * d * k := by ring
    rw [e2] at h5
    have e3 : (k ^ 2 + |lam| / 2) * d ^ 2 = k ^ 2 * d ^ 2 + |lam| / 2 * d ^ 2 := by ring
    rw [e3]
    linarith

end QuadraticBound

section Estimates

variable {X : Type*} [PseudoMetricSpace X] {φ : X → EReal} {lam : ℝ}

namespace IsEVISolutionUpTo

variable {T : ℝ} {u : ℝ → X}

/-- **Distance bound.** Along a solution on `[0, T]` started at `x₀`, under the quadratic lower
bound, `d²(u t, x₀) ≤ 2 e^{c t} C₁ / c` with `c = 2B + |λ| + 1` and `C₁ = |φ(x₀)| + A`. -/
theorem dist_sq_le (hbot : NeverBot φ) (hu : IsEVISolutionUpTo φ lam T u) {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hq : ∀ z : X, ((-A - B * dist z (u 0) ^ 2 : ℝ) : EReal) ≤ φ z) {t : ℝ}
    (ht : t ∈ Icc 0 T) :
    dist (u t) (u 0) ^ 2 ≤ 2 * Real.exp ((2 * B + |lam| + 1) * t)
      * ((|(φ (u 0)).toReal| + A) / (2 * B + |lam| + 1)) := by
  set x₀ := u 0 with hx₀def
  set c : ℝ := 2 * B + |lam| + 1 with hc
  set C₁ : ℝ := |(φ x₀).toReal| + A with hC₁
  have hc0 : 0 < c := by positivity
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hx₀ : x₀ ∈ dom φ := hu.mem_dom 0 ⟨le_rfl, ht.1.trans ht.2⟩
  have hDc : ContinuousOn (fun r => dist (u r) x₀ ^ 2) (Icc 0 T) :=
    (continuousOn_dist hu.continuousOn continuousOn_const).pow 2
  have hGc : ContinuousOn (fun r => 1 / 2 * dist (u r) x₀ ^ 2 + C₁ / c) (Icc 0 t) :=
    ((continuousOn_const.mul hDc).add continuousOn_const).mono (Icc_subset_Icc le_rfl ht.2)
  have hlow : ∀ r ∈ Icc 0 T, -A - B * dist (u r) x₀ ^ 2 ≤ (φ (u r)).toReal := by
    intro r hr
    have h1 := hq (u r)
    rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom r hr)] at h1
    exact EReal.coe_le_coe_iff.1 h1
  have H : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ t →
      (1 / 2 * dist (u b) x₀ ^ 2 + C₁ / c) - (1 / 2 * dist (u a) x₀ ^ 2 + C₁ / c)
        + -c * ∫ r in a..b, (1 / 2 * dist (u r) x₀ ^ 2 + C₁ / c) ≤ 0 := by
    intro a b ha hab hb
    have hbT : b ≤ T := hb.trans ht.2
    have hsub : Icc a b ⊆ Icc 0 T := Icc_subset_Icc ha hbT
    have hDi : IntervalIntegrable (fun r => dist (u r) x₀ ^ 2) volume a b :=
      (hDc.mono hsub).intervalIntegrable_of_Icc hab.le
    have hEi := hu.intervalIntegrable_energy hbot ha hab.le hbT
    have e1 := hu.evi x₀ hx₀ a b ha hab hbT
    unfold EVIInequality at e1
    rw [intervalIntegral.integral_add hEi (hDi.const_mul _),
      intervalIntegral.integral_const_mul] at e1
    have hEl : ∫ r in a..b, (-A - B * dist (u r) x₀ ^ 2) ≤ ∫ r in a..b, (φ (u r)).toReal :=
      intervalIntegral.integral_mono_on hab.le (intervalIntegrable_const.sub (hDi.const_mul _))
        hEi (fun r hr => hlow r (hsub hr))
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hDi.const_mul _),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hEl
    set I : ℝ := ∫ r in a..b, dist (u r) x₀ ^ 2 with hI
    have hD0 : 0 ≤ I := intervalIntegral.integral_nonneg hab.le (fun r _ => sq_nonneg _)
    have eG : ∫ r in a..b, (1 / 2 * dist (u r) x₀ ^ 2 + C₁ / c)
        = 1 / 2 * I + (b - a) * (C₁ / c) := by
      rw [intervalIntegral.integral_add (hDi.const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
    rw [eG]
    have hcC : c * ((b - a) * (C₁ / c)) = (b - a) * |(φ x₀).toReal| + (b - a) * A := by
      rw [hC₁]
      field_simp
    have hcI : c * I = 2 * B * I + |lam| * I + I := by
      rw [hc]
      ring
    have hexp : -c * (1 / 2 * I + (b - a) * (C₁ / c)) = -(1 / 2) * (c * I)
        - c * ((b - a) * (C₁ / c)) := by ring
    rw [hexp, hcI, hcC]
    have hf : (φ x₀).toReal ≤ |(φ x₀).toReal| := le_abs_self _
    have hl1 : -(lam / 2 * I) ≤ |lam| / 2 * I := by
      have := neg_abs_le lam
      nlinarith
    have hba : 0 ≤ b - a := by linarith
    have k1 : (b - a) * (φ x₀).toReal ≤ (b - a) * |(φ x₀).toReal| :=
      mul_le_mul_of_nonneg_left hf hba
    have k2 : 0 ≤ B * I := mul_nonneg hB hD0
    linarith
  have key := le_exp_mul_of_integral_le ht.1 hGc H
  rw [hx₀def, dist_self, ← hx₀def] at key
  simp only [sub_zero, neg_neg] at key
  have hq0 : 0 ≤ C₁ / c := by positivity
  have : 0 ≤ Real.exp (c * t) * (C₁ / c) := by positivity
  nlinarith

/-- **Cauchy estimate.** Along a solution on `[0, T]` started at `x₀`, with `d²(u r, x₀) ≤ M` on
`[0, T]` and the quadratic lower bound,
`½d²(u t, u s) ≤ (t - s) (|φ(x₀)| + A + B M + 2|λ| M)` for `0 ≤ s ≤ t ≤ T`. -/
theorem dist_sq_sub_le (hbot : NeverBot φ) (hu : IsEVISolutionUpTo φ lam T u) {A B M : ℝ}
    (hB : 0 ≤ B) (hq : ∀ z : X, ((-A - B * dist z (u 0) ^ 2 : ℝ) : EReal) ≤ φ z)
    (hM : ∀ r ∈ Icc 0 T, dist (u r) (u 0) ^ 2 ≤ M) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t ≤ T) :
    1 / 2 * dist (u t) (u s) ^ 2
      ≤ (t - s) * (|(φ (u 0)).toReal| + A + B * M + 2 * |lam| * M) := by
  rcases eq_or_lt_of_le hst with e | hst'
  · rw [e, dist_self, sub_self]
    simp
  have hx₀ : u 0 ∈ dom φ := hu.mem_dom 0 ⟨le_rfl, hs.trans (hst.trans ht)⟩
  have hus : u s ∈ dom φ := hu.mem_dom s ⟨hs, hst.trans ht⟩
  have hsub : Icc s t ⊆ Icc 0 T := Icc_subset_Icc hs ht
  have hM0 : 0 ≤ M := (sq_nonneg _).trans (hM 0 ⟨le_rfl, hs.trans (hst.trans ht)⟩)
  have hd : ContinuousOn (fun r => dist (u r) (u s) ^ 2) (Icc s t) :=
    (continuousOn_dist (hu.continuousOn.mono hsub) continuousOn_const).pow 2
  have hdi : IntervalIntegrable (fun r => dist (u r) (u s) ^ 2) volume s t :=
    hd.intervalIntegrable_of_Icc hst
  have hEi := hu.intervalIntegrable_energy hbot hs hst ht
  have e1 := hu.evi (u s) hus s t hs hst' ht
  unfold EVIInequality at e1
  rw [intervalIntegral.integral_add hEi (hdi.const_mul _), intervalIntegral.integral_const_mul,
    dist_self] at e1
  -- lower bound for the energy
  have hlow : ∀ r ∈ Icc s t, -A - B * M ≤ (φ (u r)).toReal := by
    intro r hr
    have h1 := hq (u r)
    rw [← coe_toReal_of_mem_dom hbot (hu.mem_dom r (hsub hr))] at h1
    have h2 := EReal.coe_le_coe_iff.1 h1
    have h3 := mul_le_mul_of_nonneg_left (hM r (hsub hr)) hB
    linarith
  have hEl : ∫ r in s..t, (-A - B * M) ≤ ∫ r in s..t, (φ (u r)).toReal :=
    intervalIntegral.integral_mono_on hst intervalIntegrable_const hEi hlow
  rw [intervalIntegral.integral_const, smul_eq_mul] at hEl
  -- bound for the squared distances
  have hdb : ∀ r ∈ Icc s t, dist (u r) (u s) ^ 2 ≤ 4 * M := by
    intro r hr
    have h1 := hM r (hsub hr)
    have h2 := hM s ⟨hs, hst.trans ht⟩
    have h3 : dist (u r) (u s) ≤ dist (u r) (u 0) + dist (u s) (u 0) := dist_triangle_right _ _ _
    have h4 : dist (u r) (u s) ^ 2 ≤ (dist (u r) (u 0) + dist (u s) (u 0)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h3 2
    nlinarith [sq_nonneg (dist (u r) (u 0) - dist (u s) (u 0))]
  have hdl : ∫ r in s..t, dist (u r) (u s) ^ 2 ≤ ∫ r in s..t, 4 * M :=
    intervalIntegral.integral_mono_on hst hdi intervalIntegrable_const hdb
  rw [intervalIntegral.integral_const, smul_eq_mul] at hdl
  have hd0 : 0 ≤ ∫ r in s..t, dist (u r) (u s) ^ 2 :=
    intervalIntegral.integral_nonneg hst (fun r _ => sq_nonneg _)
  have hl1 : -(lam / 2 * ∫ r in s..t, dist (u r) (u s) ^ 2)
      ≤ |lam| / 2 * ∫ r in s..t, dist (u r) (u s) ^ 2 := by
    have := neg_abs_le lam
    nlinarith
  have hl2 : |lam| / 2 * (∫ r in s..t, dist (u r) (u s) ^ 2) ≤ |lam| / 2 * ((t - s) * (4 * M)) :=
    mul_le_mul_of_nonneg_left hdl (by positivity)
  -- the energy at `s` is at most the initial energy
  have hEs : (φ (u s)).toReal ≤ |(φ (u 0)).toReal| := by
    have h1 := hu.energy_anti 0 s le_rfl hs (hst.trans ht)
    exact (EReal.toReal_le_toReal h1 (hbot _) (show φ (u 0) < ⊤ from hx₀).ne).trans (le_abs_self _)
  have hts : 0 ≤ t - s := by linarith
  have k1 := mul_le_mul_of_nonneg_left hEs hts
  nlinarith

end IsEVISolutionUpTo

end Estimates

section Extension

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {lam : ℝ}

/-- **Extension to the end point.** In a complete space, a curve that is a solution on every
`[0, T']` with `T' < T` has a limit `y ∈ dom φ` at `T`, and with the value `y` at `T` it is a
solution on `[0, T]`. -/
theorem exists_upTo_of_forall_lt [CompleteSpace X] (hbot : NeverBot φ)
    (hlsc : LowerSemicontinuous φ) (hw : MSConvex φ lam) {u : ℝ → X}
    (hx₀ : u 0 ∈ dom φ) {T : ℝ} (hT : 0 < T)
    (hu : ∀ T' : ℝ, 0 ≤ T' → T' < T → IsEVISolutionUpTo φ lam T' u) :
    ∃ y : X, IsEVISolutionUpTo φ lam T (fun t => if t < T then u t else y) := by
  obtain ⟨A, B, hA, hB, -, hq⟩ := exists_quadratic_lower_bound hbot hlsc hw hx₀
  set c : ℝ := 2 * B + |lam| + 1 with hc
  set C₁ : ℝ := |(φ (u 0)).toReal| + A with hC₁
  set M : ℝ := 2 * Real.exp (c * T) * (C₁ / c) with hMdef
  have hc0 : 0 < c := by positivity
  -- the distance bound on `[0, T)`
  have hM : ∀ T' : ℝ, 0 ≤ T' → T' < T → ∀ r ∈ Icc 0 T', dist (u r) (u 0) ^ 2 ≤ M := by
    intro T' hT' hT'T r hr
    have h1 := (hu T' hT' hT'T).dist_sq_le hbot hA hB hq hr
    have h2 : Real.exp (c * r) ≤ Real.exp (c * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hr.2]) hc0.le)
    have h3 : 0 ≤ C₁ / c := by positivity
    rw [hMdef]
    nlinarith
  set C₂ : ℝ := |(φ (u 0)).toReal| + A + B * M + 2 * |lam| * M with hC₂
  have hM0 : 0 ≤ M := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  -- the Cauchy estimate on `[0, T)`
  have hcauchy : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T → dist (u t) (u s) ^ 2 ≤ 2 * (t - s) * C₂ := by
    intro s t hs hst htT
    have := (hu t (hs.trans hst) htT).dist_sq_sub_le hbot hB hq
      (hM t (hs.trans hst) htT) hs hst le_rfl
    linarith
  -- the limit at `T`
  have hC : Cauchy (map u (𝓝[<] T)) := by
    refine Metric.cauchy_iff.2 ⟨map_neBot, fun ε hε => ?_⟩
    set η : ℝ := min T (ε ^ 2 / (4 * C₂ + 1)) with hη
    have hη0 : 0 < η := lt_min hT (by positivity)
    refine ⟨u '' Ioo (T - η) T, image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have hηT : η ≤ T := min_le_left _ _
    have hηε : η ≤ ε ^ 2 / (4 * C₂ + 1) := min_le_right _ _
    have ha0 : 0 ≤ a := by linarith [ha.1]
    have hb0 : 0 ≤ b := by linarith [hb.1]
    have key : dist (u a) (u b) ^ 2 ≤ 2 * η * C₂ := by
      rcases le_total a b with hab | hab
      · have h1 := hcauchy a b ha0 hab hb.2
        rw [dist_comm] at h1
        have : (b - a) * C₂ ≤ η * C₂ := mul_le_mul_of_nonneg_right (by linarith [ha.1, hb.2])
          hC₂0
        linarith
      · have h1 := hcauchy b a hb0 hab ha.2
        have : (a - b) * C₂ ≤ η * C₂ := mul_le_mul_of_nonneg_right (by linarith [hb.1, ha.2])
          hC₂0
        linarith
    have h2 : 2 * η * C₂ < ε ^ 2 := by
      have h3 : η * (4 * C₂ + 1) ≤ ε ^ 2 := by
        rw [le_div_iff₀ (by positivity)] at hηε
        exact hηε
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (key.trans_lt h2)
  obtain ⟨y, hy⟩ := CompleteSpace.complete hC
  have hyt : Tendsto u (𝓝[<] T) (𝓝 y) := hy
  -- the energy at the limit
  have hanti : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b < T → φ (u b) ≤ φ (u a) := fun a b ha hab hb =>
    (hu b (ha.trans hab) hb).energy_anti a b ha hab le_rfl
  have hyle : ∀ t : ℝ, 0 ≤ t → t < T → φ y ≤ φ (u t) := by
    intro t ht htT
    by_contra hcon
    have hlt : φ (u t) < φ y := not_le.1 hcon
    have hev : ∀ᶠ r in 𝓝[<] T, φ (u t) < φ (u r) := hyt.eventually (hlsc y _ hlt)
    obtain ⟨r, hr1, hr2⟩ := (hev.and (Ioo_mem_nhdsLT htT)).exists
    exact absurd (hanti t r ht hr2.1.le hr2.2) (not_le.2 hr1)
  have hydom : y ∈ dom φ := lt_of_le_of_lt (hyle 0 le_rfl hT) hx₀
  -- the extended curve
  set v : ℝ → X := fun t => if t < T then u t else y with hvdef
  have hvlt : ∀ t, t < T → v t = u t := fun t ht => by simp [hvdef, ht]
  have hvT : v T = y := by simp [hvdef]
  have hmem : ∀ t ∈ Icc 0 T, v t ∈ dom φ := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with e | e
    · rw [e, hvT]
      exact hydom
    · rw [hvlt t e]
      exact (hu t ht.1 e).mem_dom t ⟨ht.1, le_rfl⟩
  have hcont : ContinuousOn v (Icc 0 T) := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with e | e
    · subst e
      have h1 : ContinuousWithinAt v (Iio t) t := by
        show Tendsto v (𝓝[<] t) (𝓝 (v t))
        rw [hvT]
        refine hyt.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        exact (hvlt r hr).symm
      exact (continuousWithinAt_Iio_iff_Iic.1 h1).mono fun r hr => hr.2
    · set T' : ℝ := (t + T) / 2 with hT'
      have hT't : t < T' := by rw [hT']; linarith
      have hT'T : T' < T := by rw [hT']; linarith
      have h1 : ContinuousWithinAt u (Icc 0 T') t :=
        (hu T' (by linarith [ht.1]) hT'T).continuousOn t ⟨ht.1, hT't.le⟩
      have h2 : ContinuousWithinAt v (Icc 0 T') t :=
        h1.congr (fun r hr => hvlt r (lt_of_le_of_lt hr.2 hT'T)) (hvlt t e)
      refine h2.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Iio T', isOpen_Iio, hT't, ?_⟩)
      rintro r ⟨hr1, hr2⟩
      exact ⟨hr2.1, (show r < T' from hr1).le⟩
  have hantiv : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → φ (v b) ≤ φ (v a) := by
    intro a b ha hab hb
    rcases eq_or_lt_of_le hb with e | e
    · rw [e, hvT]
      rcases eq_or_lt_of_le (e ▸ hab : a ≤ T) with e' | e'
      · rw [e', hvT]
      · rw [hvlt a e']
        exact hyle a ha e'
    · rw [hvlt a (lt_of_le_of_lt hab e), hvlt b e]
      exact hanti a b ha hab e
  refine ⟨y, hmem, hcont, hantiv, fun w hw s t hs hst ht => ?_⟩
  rcases eq_or_lt_of_le ht with e | e
  · subst e
    refine eviInequality_of_tendsto hst (hcont.mono (Icc_subset_Icc hs le_rfl))
      (intervalIntegrable_energy_of_anti hbot hst.le
        (fun r hr => hmem r ⟨hs.trans hr.1, hr.2⟩)
        (fun a b ha hab hb => hantiv a b (hs.trans ha) hab hb))
      (fun s' t' hs' hst' ht' => ?_)
    exact eviInequality_congr hst'.le (fun r hr => hvlt r (lt_of_le_of_lt hr.2 ht'))
      ((hu t' (by linarith) ht').evi w hw s' t' (by linarith) hst' le_rfl)
  · exact eviInequality_congr hst.le (fun r hr => hvlt r (lt_of_le_of_lt hr.2 e))
      ((hu t (by linarith) e).evi w hw s t hs hst le_rfl)

end Extension

end MetricFlows
