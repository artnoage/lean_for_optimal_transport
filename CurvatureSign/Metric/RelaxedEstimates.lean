module

public import CurvatureSign.Metric.RelaxedStep
public import MetricFlows.Endpoint

/-!
# Estimates on the two ends of a relaxed step

The distance penalty in the relaxed variational inequality is affine on every constant-speed
chord starting at the new point. This transfers the endpoint Euler and energy estimates.

Author: codex
-/

@[expose] public section

namespace CurvatureSign

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec5 MetricFlows

variable {X : Type*} [MetricSpace X] {φ : X → EReal} {τ ρ ℓ : ℝ} {a x w : X}

private noncomputable def tilted (φ : X → EReal) (x : X) (c : ℝ) (z : X) : EReal :=
  φ z + ((c * dist x z : ℝ) : EReal)

private theorem tilted_dom (φ : X → EReal) (x : X) (c : ℝ) :
    dom (tilted φ x c) = dom φ := by
  ext z
  change φ z + ((c * dist x z : ℝ) : EReal) < ⊤ ↔ φ z < ⊤
  rw [lt_top_iff_ne_top, lt_top_iff_ne_top, EReal.add_ne_top_iff_ne_top_left
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _)]

private theorem tilted_neverBot (hbot : NeverBot φ) (x : X) (c : ℝ) :
    NeverBot (tilted φ x c) :=
  fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot z, EReal.coe_ne_bot _⟩

private theorem tilted_value (hbot : NeverBot φ) {z : X} (hz : z ∈ dom φ) (c : ℝ) :
    (tilted φ x c z).toReal = (φ z).toReal + c * dist x z := by
  rw [tilted, EReal.toReal_add hz.ne (hbot _) (EReal.coe_ne_top _) (EReal.coe_ne_bot _),
    EReal.toReal_coe]

private theorem tilted_endpoint (hbot : NeverBot φ) {γ : ℝ → X} {lam : ℝ}
    (hγ : IsGeodesic γ) (h0 : γ 0 = x) (hc : EndpointInequality φ lam γ) (c : ℝ) :
    EndpointInequality (tilted φ x c) lam γ := by
  intro hx hy t ht
  rw [tilted_dom] at hx hy
  have h := add_le_add (hc hx hy t ht) (le_refl ((c * dist x (γ t) : ℝ) : EReal))
  rw [← EReal.coe_add] at h
  refine h.trans_eq ?_
  rw [tilted_value hbot hx, tilted_value hbot hy, ← h0, dist_self, hγ.dist_zero_left ht]
  congr 1
  ring

private theorem IsRelaxedMMStep.exact_tilted (h : IsRelaxedMMStep φ τ ρ a x) :
    IsMMStep (tilted φ x (ρ / 2 * dist a x)) τ a x := by
  intro z
  simpa [mmFunctional, tilted, add_right_comm] using h.minimal z

/-- The observer pairing at a relaxed step. The backward chord is arbitrary and the observer
chord carries the endpoint convexity inequality. -/
theorem IsRelaxedMMStep.pairing_le (h : IsRelaxedMMStep φ τ ρ a x)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (ha : a ∈ dom φ) (hw : w ∈ dom φ)
    {ξ η : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hη : IsGeodesicBetween η x w)
    (hc : EndpointInequality φ (-ℓ) η) :
    upProd ξ η ≤ τ * ((φ w).toReal - (φ x).toReal + ℓ * Fsq w x) +
      τ * (ρ / 2 * dist a x * dist x w) := by
  let c := ρ / 2 * dist a x
  have hx := h.mem_dom hτ ha
  have ht (z : X) : z ∈ dom (tilted φ x c) ↔ z ∈ dom φ := by rw [tilted_dom]
  have hadm : IsEAdmissible (tilted φ x c) ℓ η :=
    ⟨hη.1, (ht _).2 (hη.2.1 ▸ hx), (ht _).2 (hη.2.2 ▸ hw),
      tilted_endpoint hbot hη.1 hη.2.1 hc c⟩
  have hpair := cp_euler_dir_endpoint (tilted_neverBot hbot x c) hℓ hτ h.exact_tilted
    ((ht a).2 ha) hξ hη hadm
  rw [tilted_value hbot hw, tilted_value hbot hx, dist_self, mul_zero, add_zero] at hpair
  unfold Fsq
  change _ ≤ _ + τ * (c * dist x w)
  have he := mul_le_mul_of_nonneg_left hpair hτ.le
  field_simp [hτ.ne'] at he
  nlinarith only [he]

/-- Energy drop with the correction from positive relaxation, MS-I (5.4b). -/
theorem IsRelaxedMMStep.strong_descent (h : IsRelaxedMMStep φ τ ρ a x)
    (hbot : NeverBot φ) (hτ : 0 < τ) (ha : a ∈ dom φ) {γ : ℝ → X}
    (hγ : IsGeodesicBetween γ x a) (hc : EndpointInequality φ (-ℓ) γ) :
    (1 / τ - (ℓ + ρ) / 2) * dist a x ^ 2 ≤ (φ a).toReal - (φ x).toReal := by
  let c := ρ / 2 * dist a x
  have hta : a ∈ dom (tilted φ x c) := by rwa [tilted_dom]
  have hd := ms_step_energy_endpoint (tilted_neverBot hbot x c) hτ h.exact_tilted hta hγ
    (tilted_endpoint hbot hγ.1 hγ.2.1 hc c)
  rw [tilted_value hbot ha, tilted_value hbot (h.mem_dom hτ ha), dist_self, mul_zero,
    add_zero, dist_comm x a] at hd
  dsimp [c] at hd
  field_simp [hτ.ne'] at hd ⊢
  linarith

/-- The slope at the new point is finite even if the old point has infinite slope. -/
theorem IsRelaxedMMStep.slope_le (h : IsRelaxedMMStep φ τ ρ a x)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (ha : a ∈ dom φ) :
    metricSlope φ x ≤ ((dist a x / τ + ρ / 2 * dist a x : ℝ) : EReal) := by
  have hx := h.mem_dom hτ ha
  apply metricSlope_le_of_eventually_le hbot hx (by positivity)
  intro ε hε
  have hb : ∀ᶠ z in 𝓝[≠] x, dist z x < 2 * τ * ε :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity))
  filter_upwards [hb] with z hz hzd
  have hs := h.minimal z
  unfold mmFunctional at hs
  rw [← coe_toReal_of_mem_dom hbot hx, ← coe_toReal_of_mem_dom hbot hzd,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hs
  have hsq := pow_le_pow_left₀ dist_nonneg (dist_triangle a x z) 2
  rw [dist_comm z x] at hz
  have hrem := mul_le_mul_of_nonneg_left hz.le (dist_nonneg (x := x) (y := z))
  field_simp [hτ.ne'] at hs ⊢
  nlinarith only [hs, hsq, hrem]

/-- Both the next speed and the next slope propagate with the factor in MS-I (5.4c). -/
theorem IsRelaxedMMStep.speed_slope (h : IsRelaxedMMStep φ τ ρ a x)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (hρ : 0 ≤ ρ)
    (hsmall : (ℓ + ρ) * τ ≤ 1) (ha : a ∈ dom φ) (hfin : metricSlope φ a < ⊤)
    {γ : ℝ → X} (hγ : IsGeodesicBetween γ a x) (hc : EndpointInequality φ (-ℓ) γ) :
    (1 - (ℓ + ρ) * τ) * max (dist a x / τ) (slopeR φ x) ≤ slopeR φ a := by
  have hd := h.strong_descent hbot hτ ha hγ.reverse (endpointInequality_reverse hc)
  have hs := ms_slope_inequality_endpoint hbot (neg_nonpos.2 hℓ) ha hfin (h.mem_dom hτ ha) hγ hc
  have hnx := metricSlope_toReal_le (h.slope_le hbot hτ hρ ha)
  let d := dist a x
  have hS : 0 ≤ slopeR φ a := slopeR_nonneg _ _
  have speed : (1 - (ℓ + ρ / 2) * τ) * (d / τ) ≤ slopeR φ a := by
    rcases eq_or_lt_of_le (dist_nonneg (x := a) (y := x)) with he | hp
    · simpa [d, ← he] using hS
    · dsimp [d, slopeR]
      field_simp [hτ.ne'] at hd ⊢
      by_contra! hbad
      nlinarith only [hd, mul_le_mul_of_nonneg_left hs hτ.le, mul_lt_mul_of_pos_right hbad hp]
  have slack : (1 - (ℓ + ρ) * τ) * (d / τ + ρ / 2 * d) ≤ slopeR φ a := by
    apply le_trans _ speed
    field_simp [hτ.ne']
    nlinarith only [mul_nonneg (mul_nonneg (add_nonneg hℓ hρ) hρ)
      (mul_nonneg (sq_nonneg τ) (show 0 ≤ d from dist_nonneg))]
  apply le_trans _ slack
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.2 hsmall)
  exact max_le (le_add_of_nonneg_right (by dsimp [d]; positivity)) hnx

/-- The turn defect at two consecutive relaxed steps with the designated incoming chord.
Stationary edges require no exceptional case. -/
theorem relaxed_turn_le {b : X} (h : IsRelaxedMMStep φ τ ρ a x) (hk : IsRelaxedMMStep φ τ ρ x b)
    (hbot : NeverBot φ) (hτ : 0 < τ) (hℓ : 0 ≤ ℓ) (ha : a ∈ dom φ)
    {ξ ζ : ℝ → X} (hξ : IsGeodesicBetween ξ x a) (hζ : IsGeodesicBetween ζ x b)
    (hc : EndpointInequality φ (-ℓ) ζ) :
    DeltaSq ξ ζ ≤ dist a x ^ 2 - dist x b ^ 2 + (2 * ℓ + ρ) * τ * dist x b ^ 2 +
      ρ * τ * dist a x * dist x b := by
  have hx := h.mem_dom hτ ha
  have hp := h.pairing_le hbot hτ hℓ ha (hk.mem_dom hτ hx) hξ hζ hc
  have hd := hk.strong_descent hbot hτ hx hζ.reverse (endpointInequality_reverse hc)
  unfold Fsq at hp
  unfold DeltaSq
  rw [hξ.2.1, hξ.2.2, hζ.2.1, hζ.2.2, dist_comm x a]
  field_simp [hτ.ne'] at hd
  nlinarith only [hp, hd]

end CurvatureSign
