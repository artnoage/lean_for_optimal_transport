module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.R.PowerStepAngles
public import EVIPaper.Found.E.DensityBoundBands
public import EVIPaper.Found.E.DensityBoundSplice
public import EVIPaper.Found.E.TransportGrowth
public import EVIPaper.Inst.Sec4.NegativePowerEnergy
public import EVIPaper.Sec5.CompactMeasureRegularity
import Mathlib.Tactic

/-!
# Lower density bounds for a spherical negative-power step

On a complete second-countable metric space, a minimizing step immediately gives a
positive density relative to a nonzero finite reference. For an absolutely continuous
source with a positive density floor, the second estimate propagates that floor.
Proofs by antigravity. Canonical integration by codex.
-/

@[expose] public section

noncomputable section

namespace EVIPaper.E6

open MeasureTheory Set Filter Real Topology
open EVIPaper EVIPaper.Sec2 EVIPaper.Sec3 EVIPaper.Sec4 EVIPaper.Sec5 EVIPaper.Sec8
open scoped ENNReal NNReal ContDiff

private theorem mul_cos_le_sin_unit {u : ℝ} (h0 : 0 ≤ u) (hpi : u ≤ Real.pi / 2) :
    u * Real.cos u ≤ Real.sin u := by
  let g : ℝ → ℝ := fun t ↦ Real.sin t - t * Real.cos t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sin t) t := fun t ↦ by
    have h1 := Real.hasDerivAt_sin t
    have h2 := (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Icc 0 (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hderiv t).deriv]
        rw [interior_Icc] at ht
        exact mul_nonneg ht.1.le
          (Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le (ht.2.le.trans (by linarith [Real.pi_pos]))))
  have hle := hmono ⟨le_rfl, by positivity⟩ ⟨h0, hpi⟩ h0
  dsimp only [g] at hle
  norm_num at hle
  linarith

/-- Global trigonometric bound `(3.2)` in `shkSinc` form, handling `θ = 0` and `θ = π / 2` uniformly. -/
private theorem cos_sub_mul_shkSinc_le {θ a : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi / 2) (_ha0 : 0 ≤ a) :
    (a ≤ 1 → Real.cos θ - a * shkSinc θ ≤ 1 - a) ∧
    (1 ≤ a → Real.cos θ - a * shkSinc θ ≤ 0) := by
  have hcs : Real.cos θ ≤ shkSinc θ := by
    rcases h0.eq_or_lt with rfl | hpos
    · simp
    · rw [shkSinc_of_ne_zero hpos.ne', le_div_iff₀ hpos]
      simpa [mul_comm] using mul_cos_le_sin_unit hpos.le hpi
  have hsinc_pos : 0 < shkSinc θ := shkSinc_pos h0 hpi
  have hsinc_le1 : shkSinc θ ≤ 1 := shkSinc_le_one h0
  constructor
  · intro ha1
    have h1 : a * (1 - shkSinc θ) ≤ 1 - shkSinc θ :=
      mul_le_of_le_one_left (sub_nonneg.mpr hsinc_le1) ha1
    linarith
  · intro ha1
    have h1 : 1 * shkSinc θ ≤ a * shkSinc θ := mul_le_mul_of_nonneg_right ha1 hsinc_pos.le
    linarith

/-- Global arccos-log inequality `(3.1)`: for `θ ∈ [0, π/2]` and `s ∈ [0, 1)`,
`½ arccos²(√(1 - s) cos θ) - ½ θ² ≤ -½ log(1 - s)`. -/
private theorem shk_arccos_log_bound' {θ s : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    1 / 2 * Real.arccos (Real.sqrt (1 - s) * Real.cos θ) ^ 2 - 1 / 2 * θ ^ 2 ≤
      -(1 / 2) * Real.log (1 - s) := by
  by_cases hθeq : θ = Real.pi / 2
  · subst hθeq
    simp only [Real.cos_pi_div_two, mul_zero, Real.arccos_zero, sub_self]
    have hlog : Real.log (1 - s) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hθlt : θ < Real.pi / 2 := lt_of_le_of_ne hθpi hθeq
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθlt⟩
  let f : ℝ → ℝ := fun u ↦
    -(1 / 2) * Real.log (1 - u) - 1 / 2 * Real.arccos (Real.sqrt (1 - u) * Real.cos θ) ^ 2
  have hf_cont : ContinuousOn f (Icc 0 s) := by
    intro u hu
    have h1u : 1 - u ≠ 0 := by linarith [hu.2, hs1]
    have h1 : ContinuousAt (fun x : ℝ ↦ -(1 / 2) * Real.log (1 - x)) u :=
      continuousAt_const.mul ((Real.continuousAt_log h1u).comp (continuousAt_const.sub continuousAt_id))
    have h2 : ContinuousAt (fun x : ℝ ↦ 1 / 2 * Real.arccos (Real.sqrt (1 - x) * Real.cos θ) ^ 2) u := by
      fun_prop
    exact (h1.sub h2).continuousWithinAt
  have hf_deriv : ∀ u ∈ Ioo 0 s, ∃ d ≥ 0, HasDerivAt f d u := by
    intro u hu
    have h1u_pos : 0 < 1 - u := by linarith [hu.2, hs1]
    have hsq_pos : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr h1u_pos
    have hsq_lt1 : Real.sqrt (1 - u) < 1 := by
      rw [Real.sqrt_lt' zero_lt_one]; linarith [hu.1]
    let z := Real.sqrt (1 - u) * Real.cos θ
    have hz_pos : 0 < z := mul_pos hsq_pos hcos_pos
    have hz_lt1 : z < 1 := by
      have hcle : Real.cos θ ≤ 1 := Real.cos_le_one θ
      nlinarith
    have hlog_d : HasDerivAt (fun x : ℝ ↦ -(1 / 2) * Real.log (1 - x)) (1 / (2 * (1 - u))) u := by
      have h1 := (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).log h1u_pos.ne').const_mul
        (-(1 / 2))
      convert h1 using 1; field_simp [h1u_pos.ne']; ring
    have hsq_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x)) (-(1 / (2 * Real.sqrt (1 - u)))) u := by
      have h1 := ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)).sqrt h1u_pos.ne'
      convert h1 using 1; ring
    have hz_d : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x) * Real.cos θ)
        (-(Real.cos θ / (2 * Real.sqrt (1 - u)))) u := by
      convert hsq_d.mul_const (Real.cos θ) using 1; ring
    have ha_d : HasDerivAt (fun x : ℝ ↦ Real.arccos (Real.sqrt (1 - x) * Real.cos θ))
        (-(1 / Real.sqrt (1 - z ^ 2)) * (-(Real.cos θ / (2 * Real.sqrt (1 - u))))) u := by
      simpa only [Function.comp_def] using
        HasDerivAt.comp u (Real.hasDerivAt_arccos (by linarith) hz_lt1.ne) hz_d
    have hterm_d : HasDerivAt
        (fun x : ℝ ↦ 1 / 2 * Real.arccos (Real.sqrt (1 - x) * Real.cos θ) ^ 2)
        (Real.arccos z * z / (2 * (1 - u) * Real.sqrt (1 - z ^ 2))) u := by
      have hpow := (ha_d.fun_pow 2).const_mul (1 / 2)
      convert hpow using 1
      have hsq_sq : Real.sqrt (1 - u) ^ 2 = 1 - u := Real.sq_sqrt h1u_pos.le
      have hne_rt : Real.sqrt (1 - z ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by nlinarith [hz_pos, hz_lt1])).ne'
      dsimp only [z]
      field_simp [h1u_pos.ne', hsq_pos.ne', hne_rt]
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, hsq_sq]
      ring
    let φ := Real.arccos z
    have hφ0 : 0 ≤ φ := Real.arccos_nonneg z
    have hφpi : φ ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.mpr hz_pos.le
    have hcosφ : Real.cos φ = z := Real.cos_arccos (by linarith) hz_lt1.le
    have hsinφ : Real.sin φ = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
    have hsin_pos : 0 < Real.sqrt (1 - z ^ 2) := Real.sqrt_pos.mpr (by nlinarith [hz_pos, hz_lt1])
    have hle_d : φ * z / (2 * (1 - u) * Real.sqrt (1 - z ^ 2)) ≤ 1 / (2 * (1 - u)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmc := mul_cos_le_sin_unit hφ0 hφpi
      rw [hcosφ, hsinφ] at hmc
      nlinarith
    refine ⟨1 / (2 * (1 - u)) - φ * z / (2 * (1 - u) * Real.sqrt (1 - z ^ 2)),
      sub_nonneg.mpr hle_d, hlog_d.fun_sub hterm_d⟩
  have hmono : MonotoneOn f (Icc 0 s) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) hf_cont
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨_, _, hd⟩ := hf_deriv u hu
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      obtain ⟨d, hd0, hd⟩ := hf_deriv u hu
      rwa [hd.deriv]
  have hf_le := hmono (left_mem_Icc.mpr hs0) (right_mem_Icc.mpr hs0) hs0
  have hf0 : f 0 = -(1 / 2) * θ ^ 2 := by
    simp only [f, sub_zero, Real.log_one, mul_zero, Real.sqrt_one, one_mul, zero_sub]
    rw [Real.arccos_cos hθ0 (hθpi.trans (by linarith [Real.pi_pos]))]
    ring
  rw [hf0] at hf_le
  dsimp only [f] at hf_le
  linarith

/-- Convexity slope inequality for `negPow q`: for `0 < q < 1`, `0 ≤ u ≤ v ≤ b`, and `0 < b`,
`negPow q v - negPow q u ≤ (-q * b ^ (q - 1)) * (v - u)`. -/
private theorem negPow_sub_le_deriv_mul {q b u v : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hb : 0 < b) (hu : 0 ≤ u) (huv : u ≤ v) (hvb : v ≤ b) :
    negPow q v - negPow q u ≤ (-q * b ^ (q - 1)) * (v - u) := by
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hsub_b : ∀ x : ℝ, 0 ≤ x → negPow q b + (-q * b ^ (q - 1)) * (x - b) ≤ negPow q x := by
    intro x hx
    have hderiv_at : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt (negPow q) (-q * t ^ (q - 1)) t := fun t ht ↦ by
      have h1 := ((hasDerivAt_id' t).rpow_const (p := q) (Or.inl ht.ne')).fun_neg
      exact h1.congr_deriv (by ring)
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · have h0 : negPow q 0 = 0 := by simp [negPow, Real.zero_rpow hq0.ne']
      rw [h0]
      have hpow : b ^ (q - 1) * b = b ^ q := by
        conv_rhs => rw [show q = (q - 1) + 1 by ring]
        rw [Real.rpow_add hb, Real.rpow_one]
      have hcalc : negPow q b + (-q * b ^ (q - 1)) * (0 - b) = -(1 - q) * b ^ q := by
        dsimp only [negPow]
        calc -(b ^ q) + -q * b ^ (q - 1) * (0 - b)
            = -(b ^ q) + q * (b ^ (q - 1) * b) := by ring
          _ = -(b ^ q) + q * b ^ q := by rw [hpow]
          _ = -(1 - q) * b ^ q := by ring
      rw [hcalc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg hb.le q)
    · -- Mean value theorem on `[min x b, max x b] ⊆ (0, ∞)` where `t ↦ -q t^(q-1)` is increasing
      rcases lt_trichotomy x b with hxb | rfl | hbx
      · obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope (negPow q) hxb
          (fun t ht ↦ (hderiv_at t (lt_of_lt_of_le hx_pos ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv_at t (hx_pos.trans ht.1)).differentiableAt.differentiableWithinAt)
        rw [(hderiv_at c (hx_pos.trans hc.1)).deriv] at hderiv_eq
        have hmono : -q * c ^ (q - 1) ≤ -q * b ^ (q - 1) := by
          have hr : b ^ (q - 1) ≤ c ^ (q - 1) :=
            Real.rpow_le_rpow_of_nonpos (hx_pos.trans hc.1) hc.2.le (by linarith)
          nlinarith
        have hslope : negPow q b - negPow q x = (-q * c ^ (q - 1)) * (b - x) := by
          rw [eq_div_iff (by linarith : b - x ≠ 0)] at hderiv_eq
          linarith
        nlinarith
      · simp
      · obtain ⟨c, hc, hderiv_eq⟩ := exists_deriv_eq_slope (negPow q) hbx
          (fun t ht ↦ (hderiv_at t (lt_of_lt_of_le hb ht.1)).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv_at t (hb.trans ht.1)).differentiableAt.differentiableWithinAt)
        rw [(hderiv_at c (hb.trans hc.1)).deriv] at hderiv_eq
        have hmono : -q * b ^ (q - 1) ≤ -q * c ^ (q - 1) := by
          have hr : c ^ (q - 1) ≤ b ^ (q - 1) :=
            Real.rpow_le_rpow_of_nonpos hb hc.1.le (by linarith)
          nlinarith
        have hslope : negPow q x - negPow q b = (-q * c ^ (q - 1)) * (x - b) := by
          rw [eq_div_iff (by linarith : x - b ≠ 0)] at hderiv_eq
          linarith
        nlinarith
  rcases huv.eq_or_lt with rfl | huv_lt
  · simp
  rcases hvb.eq_or_lt with rfl | hvb_lt
  · linarith [hsub_b u hu]
  · have hbu : 0 < b - u := by linarith
    let lam : ℝ := (b - v) / (b - u)
    have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hbu.le
    have h1lam : 1 - lam = (v - u) / (b - u) := by
      dsimp only [lam]; field_simp [hbu.ne']; ring
    have h1lam0 : 0 ≤ 1 - lam := by rw [h1lam]; exact div_nonneg (by linarith) hbu.le
    have hv_eq : lam * u + (1 - lam) * b = v := by
      rw [h1lam]; dsimp only [lam]; field_simp [hbu.ne']; ring
    have hconv := hE.convexOn.2 hu hb.le hlam0 h1lam0 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [hv_eq] at hconv
    have h1 : negPow q v - negPow q u ≤ (1 - lam) * (negPow q b - negPow q u) := by linarith
    have h2 : negPow q b - negPow q u ≤ (-q * b ^ (q - 1)) * (b - u) := by
      linarith [hsub_b u hu]
    have h3 := mul_le_mul_of_nonneg_left h2 h1lam0
    have h4 : (1 - lam) * ((-q * b ^ (q - 1)) * (b - u)) = (-q * b ^ (q - 1)) * (v - u) := by
      rw [h1lam]; field_simp [hbu.ne']
    linarith

/-- If every strict sublevel `{f ≤ ξ}` (`ξ < b`) has `m`-measure zero for nonnegative `f`,
then `b ≤ f` `m`-a.e. -/
private theorem ae_lower_of_level_null' {X : Type*} [MeasurableSpace X] (m : Measure X)
    {f : X → ℝ} (_hf_nn : ∀ x, 0 ≤ f x) {b : ℝ} (hb : 0 < b)
    (hnull : ∀ ξ : ℝ≥0, (ξ : ℝ) < b → m {x | f x ≤ (ξ : ℝ)} = 0) :
    ∀ᵐ x ∂m, b ≤ f x := by
  have hsub : {x | ¬ b ≤ f x} ⊆ ⋃ n : ℕ, {x | f x ≤ b * (1 - 1 / ((n : ℝ) + 2))} := by
    intro x hx
    simp only [mem_ofPred_eq, not_le] at hx
    obtain ⟨n, hn⟩ := exists_nat_gt (b / (b - f x))
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hpos : 0 < b - f x := by linarith
    have h1 : b / ((n : ℝ) + 2) < b - f x := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : b < (n : ℝ) * (b - f x) := (div_lt_iff₀ hpos).mp hn
      nlinarith
    have h2 : b * (1 - 1 / ((n : ℝ) + 2)) = b - b / ((n : ℝ) + 2) := by ring
    show f x ≤ b * (1 - 1 / ((n : ℝ) + 2))
    linarith
  rw [ae_iff]
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hnn : 0 ≤ b * (1 - 1 / ((n : ℝ) + 2)) := by
    refine mul_nonneg hb.le (sub_nonneg.mpr ?_)
    exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
  have hlt : b * (1 - 1 / ((n : ℝ) + 2)) < b := by
    have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  exact hnull ⟨b * (1 - 1 / ((n : ℝ) + 2)), hnn⟩ hlt

private theorem tendsto_one_sub_rpow_div (q : ℝ) :
    Tendsto (fun s : ℝ ↦ (1 - (1 - s) ^ q) / s) (𝓝[≠] 0) (𝓝 q) := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - (1 - s) ^ q) q 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ q) (-q) 0 := by
      have ha := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).rpow_const (p := q) (Or.inl (by norm_num))
      simpa using ha
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1
  have hlim := hd.tendsto_slope_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [smul_eq_mul, div_eq_inv_mul]

private theorem tendsto_neg_log_one_sub_div :
    Tendsto (fun s : ℝ ↦ -Real.log (1 - s) / s) (𝓝[≠] 0) (𝓝 1) := by
  have hd : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) 1 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1) 0 := by
      have ha := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).log (by norm_num)
      simpa using ha
    simpa using h1.fun_neg
  have hlim := hd.tendsto_slope_zero
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s _
  simp [smul_eq_mul, div_eq_inv_mul]

/-- `[on actual measures]` **D2–D3 Theorem 3.2(2), `c_min = 0` with the homogeneous
constant `M_E = q * V ^ (1 - q)`:** on any Polish space with finite nonzero reference `m`,
for `0 < q < 1`, `τ > 0`, arbitrary `μ : SHKMeasure X` (possibly singular), and an exact `SHK`
minimizing step `IsMMStep (negPowerEnergy m q) τ μ ν`, any `b > 0` satisfying
`1 + 2 * τ * (-q * b ^ (q - 1) + q * (m univ).toReal ^ (1 - q)) < 0` gives
`∀ᵐ x ∂m, b ≤ measureDensity ν.toHKMeasure m x`. -/
theorem shk_negPower_oneStep_lower_creation {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (m : Measure X) [IsFiniteMeasure m] (hm : m univ ≠ 0) {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hτ : 0 < τ) {μ ν : SHKMeasure X}
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ (negPowerEnergy m q z.toHKMeasure : EReal)) τ μ ν)
    {b : ℝ} (hb : 0 < b)
    (hneg : 1 + 2 * τ * (-q * b ^ (q - 1) + q * (m univ).toReal ^ (1 - q)) < 0) :
    ∀ᵐ x ∂m, b ≤ measureDensity ν.toHKMeasure m x := by
  let V : ℝ := (m univ).toReal
  have hV : 0 < V := ENNReal.toReal_pos hm (measure_ne_top m univ)
  let e : ℝ := -q * b ^ (q - 1)
  have hμ_mass : ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (μ.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hE_holder : -negPowerEnergy m q ν.toHKMeasure ≤ V ^ (1 - q) := by
    have h := negPowerEnergy_holder_lower m hq0 hq1 ν.toHKMeasure
    change -(V ^ (1 - q) * ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal ^ q) ≤
      negPowerEnergy m q ν.toHKMeasure at h
    rw [hν_mass, Real.one_rpow, mul_one] at h
    linarith
  apply ae_lower_of_level_null' m (measureDensity_nonneg ν.toHKMeasure m) hb
  intro ξ hξ
  by_contra hpos
  let B : Set X := {x | measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ)}
  have hB : MeasurableSet B := measurableSet_le (measureDensity_measurable ν.toHKMeasure m) measurable_const
  have hmB_pos : 0 < (m B).toReal := ENNReal.toReal_pos hpos (measure_ne_top m B)
  -- As `s ↓ 0`, `(-log(1-s)/s)/(2τ) + e + ((1-(1-s)^q)/s) * V^(1-q) → (1 + 2τ(e + q V^(1-q)))/(2τ) < 0`
  have hlim_neg : 1 / (2 * τ) + e + q * V ^ (1 - q) < 0 := by
    have h1 : 1 / (2 * τ) + e + q * V ^ (1 - q) =
        (1 + 2 * τ * (e + q * V ^ (1 - q))) / (2 * τ) := by field_simp [hτ.ne']; ring
    rw [h1]
    exact div_neg_of_neg_of_pos hneg (by positivity)
  have hlim_f : Tendsto (fun s : ℝ ↦
      (-Real.log (1 - s) / s) / (2 * τ) + e + ((1 - (1 - s) ^ q) / s) * V ^ (1 - q))
      (𝓝[>] 0) (𝓝 (1 / (2 * τ) + e + q * V ^ (1 - q))) := by
    have h1 := (tendsto_neg_log_one_sub_div.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).div_const (2 * τ)
    have h2 := (tendsto_one_sub_rpow_div q |>.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)).mul_const (V ^ (1 - q))
    exact (h1.add tendsto_const_nhds).add h2
  let s_cap : ℝ := min (1 / 2) (((b - (ξ : ℝ)) * (m B).toReal) / 2)
  have hs_cap_pos : 0 < s_cap := lt_min (by norm_num) (by positivity)
  have hev_small : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo 0 s_cap := Ioo_mem_nhdsGT hs_cap_pos
  have hev_neg := hlim_f.eventually (gt_mem_nhds hlim_neg)
  obtain ⟨s_real, ⟨hs_pos, hs_lt_cap⟩, hF_neg⟩ := (hev_small.and hev_neg).exists
  have hs_lt1 : s_real < 1 := (hs_lt_cap.trans_le (min_le_left _ _)).trans (by norm_num)
  have hs_band : (ξ : ℝ) + s_real / (m B).toReal ≤ b := by
    have h1 : s_real ≤ ((b - (ξ : ℝ)) * (m B).toReal) / 2 :=
      hs_lt_cap.le.trans (min_le_right _ _)
    have h2 : s_real / (m B).toReal ≤ b - (ξ : ℝ) :=
      (div_le_iff₀ hmB_pos).mpr (by linarith)
    linarith
  let s : ℝ≥0 := ⟨s_real, hs_pos.le⟩
  let om : ℝ≥0 := ⟨1 - s_real, by linarith⟩
  let σ_meas : Measure X := (m B)⁻¹ • m.restrict B
  have hσ_prob : IsProbabilityMeasure σ_meas := ⟨by
    simp only [σ_meas, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hpos (measure_ne_top m B)⟩
  let σF : FiniteMeasure X := ⟨σ_meas, inferInstance⟩
  let ηF : FiniteMeasure X := om • ν.toHKMeasure.toFiniteMeasure + s • σF
  have hη_univ : (ηF : Measure X) univ = 1 := by
    simp only [ηF, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, Measure.add_apply,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
    have hν1 : (ν.toHKMeasure.toFiniteMeasure : Measure X) univ = 1 := by
      change (ν.toProbabilityMeasure : Measure X) univ = 1; exact measure_univ
    have hσ1 : (σF : Measure X) univ = 1 := hσ_prob.measure_univ
    rw [hν1, hσ1, mul_one, mul_one, ← ENNReal.coe_add]
    have hsum : om + s = 1 := by apply NNReal.coe_injective; change (1 - s_real) + s_real = 1; ring
    rw [hsum, ENNReal.coe_one]
  let η : SHKMeasure X := ⟨⟨ηF.toMeasure, ⟨hη_univ⟩⟩⟩
  -- Distance increment via `shk_arccos_log_bound'`
  have hdist_shk : (dist μ η ^ 2 - dist μ ν ^ 2) / (2 * τ) ≤ -Real.log (1 - s_real) / (2 * τ) := by
    let θ := dist μ ν
    have hθ0 : 0 ≤ θ := dist_nonneg
    have hθpi : θ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ ν
    have hhk_le2 : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
      have h := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
      rw [hμ_mass, hν_mass] at h; linarith
    have hcosθ : Real.cos θ = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by
      simp only [θ, SHKMeasure.dist_eq_arccos]
      exact Real.cos_arccos (by linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)])
        (by linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)])
    let r_om : ℝ≥0 := ⟨Real.sqrt (1 - s_real), Real.sqrt_nonneg _⟩
    have hscale_eq : ν.toHKMeasure.scaleRadius r_om = ⟨om • ν.toHKMeasure.toFiniteMeasure⟩ := by
      apply HKMeasure.equiv.injective
      change r_om ^ 2 • ν.toHKMeasure.toFiniteMeasure = om • ν.toHKMeasure.toFiniteMeasure
      congr 1; apply NNReal.coe_injective
      change Real.sqrt (1 - s_real) ^ 2 = 1 - s_real
      exact Real.sq_sqrt (by linarith)
    have hhk_η : hkDistance μ.toHKMeasure η.toHKMeasure ^ 2 ≤
        2 - 2 * Real.sqrt (1 - s_real) * Real.cos θ := by
      have hadd := hkDistance_sq_add_le μ.toHKMeasure (ν.toHKMeasure.scaleRadius r_om) ⟨0⟩ ⟨s • σF⟩
      have hμ0 : (⟨μ.toHKMeasure.toFiniteMeasure + 0⟩ : HKMeasure X) = μ.toHKMeasure := by simp
      have hηeq : (⟨(ν.toHKMeasure.scaleRadius r_om).toFiniteMeasure + s • σF⟩ : HKMeasure X) =
          η.toHKMeasure := by rw [hscale_eq]; rfl
      rw [hμ0, hηeq, hkDistance_zero_left_sq] at hadd
      have hsc := hkDistance_sq_scaleRadius μ.toHKMeasure ν.toHKMeasure 1 r_om
      simp only [HKMeasure.scaleRadius_one, NNReal.coe_one, one_mul, one_pow] at hsc
      rw [hμ_mass, hν_mass] at hsc
      have hr_coe : (r_om : ℝ) = Real.sqrt (1 - s_real) := rfl
      have hr_sq : Real.sqrt (1 - s_real) ^ 2 = 1 - s_real := Real.sq_sqrt (by linarith)
      rw [hr_coe] at hsc
      have hs_mass : (((s • σF : FiniteMeasure X) : Measure X) univ).toReal = s_real := by
        rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
          show (σF : Measure X) univ = 1 from hσ_prob.measure_univ, mul_one, ENNReal.coe_toReal]
        rfl
      rw [hs_mass] at hadd
      have hhk_eq : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 = 2 - 2 * Real.cos θ := by linarith
      rw [hhk_eq, hr_sq] at hsc
      linarith
    have harc_le : dist μ η ≤ Real.arccos (Real.sqrt (1 - s_real) * Real.cos θ) := by
      rw [SHKMeasure.dist_eq_arccos]
      exact Real.arccos_le_arccos (by linarith)
    have hsq_le : dist μ η ^ 2 ≤ Real.arccos (Real.sqrt (1 - s_real) * Real.cos θ) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg harc_le 2
    have hlog := shk_arccos_log_bound' hθ0 hθpi hs_pos.le hs_lt1
    have hdiv := div_le_div_of_nonneg_right (show dist μ η ^ 2 - θ ^ 2 ≤ -Real.log (1 - s_real) by linarith)
      (by positivity : (0 : ℝ) ≤ 2 * τ)
    exact hdiv
  -- Density of `η` and exact homogeneous energy increment
  have hdens_η : ∀ᵐ x ∂m, measureDensity η.toHKMeasure m x =
      (1 - s_real) * measureDensity ν.toHKMeasure m x +
        (s_real / (m B).toReal) * B.indicator (fun _ ↦ (1 : ℝ)) x := by
    let c_σ : ℝ≥0 := s * (m B).toNNReal⁻¹
    have hc_σ_coe : (c_σ : ℝ≥0∞) = (s : ℝ≥0∞) * (m B)⁻¹ := by
      rw [ENNReal.coe_mul, ENNReal.coe_inv (ENNReal.toNNReal_ne_zero.mpr ⟨hpos, measure_ne_top m B⟩),
        ENNReal.coe_toNNReal (measure_ne_top m B)]
    have h1 := Measure.rnDeriv_add' (om • ν.toHKMeasure.toFiniteMeasure).toMeasure (s • σF).toMeasure m
    have h2 := Measure.rnDeriv_smul_left ν.toHKMeasure.toFiniteMeasure.toMeasure m om
    have h3 : (s • σF).toMeasure.rnDeriv m =ᵐ[m]
        (c_σ : ℝ≥0∞) • B.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
      have hsc : (s • σF).toMeasure = c_σ • m.restrict B := by
        change (s : ℝ≥0∞) • ((m B)⁻¹ • m.restrict B) = (c_σ : ℝ≥0∞) • m.restrict B
        rw [smul_smul, hc_σ_coe]
      rw [hsc]
      filter_upwards [Measure.rnDeriv_smul_left (m.restrict B) m c_σ,
        Measure.rnDeriv_restrict m m hB, Measure.rnDeriv_self m] with x hx1 hx2 hx3
      rw [hx1, Pi.smul_apply, ENNReal.smul_def, hx2, Pi.smul_apply]
      by_cases hxB : x ∈ B <;> simp [hxB, hx3]
    filter_upwards [h1, h2, h3, Measure.rnDeriv_lt_top ν.toHKMeasure.toFiniteMeasure.toMeasure m]
      with x h1x h2x h3x hlt
    change (((om • ν.toHKMeasure.toFiniteMeasure).toMeasure + (s • σF).toMeasure).rnDeriv m x).toReal = _
    rw [h1x, Pi.add_apply, FiniteMeasure.toMeasure_smul, h2x, Pi.smul_apply, ENNReal.smul_def,
      smul_eq_mul, h3x, Pi.smul_apply, smul_eq_mul]
    have hf1 : (om : ℝ≥0∞) * ν.toHKMeasure.toFiniteMeasure.toMeasure.rnDeriv m x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top hlt.ne
    have hf2 : (c_σ : ℝ≥0∞) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ≠ ⊤ := by
      by_cases hxB : x ∈ B <;> simp [hxB]
    rw [ENNReal.toReal_add hf1 hf2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
      ENNReal.coe_toReal]
    have hc_real : (c_σ : ℝ) = s_real / (m B).toReal := by
      dsimp only [c_σ]; rw [NNReal.coe_mul, NNReal.coe_inv, div_eq_mul_inv]; rfl
    rw [hc_real]
    by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem hxB, ENNReal.toReal_one, mul_one]; rfl
    · simp only [Set.indicator_of_notMem hxB, ENNReal.toReal_zero, mul_zero, add_zero]; rfl
  have hpoint_E : ∀ᵐ x ∂m,
      negPow q (measureDensity η.toHKMeasure m x) - negPow q (measureDensity ν.toHKMeasure m x) ≤
        e * ((s_real / (m B).toReal) * B.indicator (fun _ ↦ (1 : ℝ)) x) +
          (1 - (1 - s_real) ^ q) * measureDensity ν.toHKMeasure m x ^ q := by
    filter_upwards [hdens_η] with x hx
    rw [hx]
    have hhom : negPow q ((1 - s_real) * measureDensity ν.toHKMeasure m x) -
        negPow q (measureDensity ν.toHKMeasure m x) =
        (1 - (1 - s_real) ^ q) * measureDensity ν.toHKMeasure m x ^ q := by
      dsimp only [negPow]
      rw [Real.mul_rpow (by linarith) (measureDensity_nonneg ν.toHKMeasure m x)]
      ring
    by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem hxB, mul_one]
      have hξx : measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ) := hxB
      have hbase_nn : 0 ≤ (1 - s_real) * measureDensity ν.toHKMeasure m x :=
        mul_nonneg (by linarith) (measureDensity_nonneg ν.toHKMeasure m x)
      have hbase_le : (1 - s_real) * measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ) :=
        (mul_le_of_le_one_left (measureDensity_nonneg ν.toHKMeasure m x) (by linarith)).trans hξx
      have hslope := negPow_sub_le_deriv_mul hq0 hq1 hb hbase_nn
        (le_add_of_nonneg_right (div_nonneg hs_pos.le hmB_pos.le))
        (by linarith)
      have hdiff : (1 - s_real) * measureDensity ν.toHKMeasure m x + s_real / (m B).toReal -
          (1 - s_real) * measureDensity ν.toHKMeasure m x = s_real / (m B).toReal := by ring
      rw [hdiff] at hslope
      linarith
    · simp only [Set.indicator_of_notMem hxB, mul_zero, add_zero]
      linarith
  have hiη : Integrable (fun x ↦ negPow q (measureDensity η.toHKMeasure m x)) m :=
    (integrable_negPowerMoment m hq0 hq1 η.toHKMeasure).neg
  have hiν : Integrable (fun x ↦ negPow q (measureDensity ν.toHKMeasure m x)) m :=
    (integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).neg
  have hlin_B : Integrable (fun x ↦ (s_real / (m B).toReal) * B.indicator (fun _ ↦ (1 : ℝ)) x) m :=
    ((integrable_const (1 : ℝ)).indicator hB).const_mul _
  have hdE : negPowerEnergy m q η.toHKMeasure - negPowerEnergy m q ν.toHKMeasure ≤
      e * s_real + (1 - (1 - s_real) ^ q) * V ^ (1 - q) := by
    have hE_eq (z : SHKMeasure X) : negPowerEnergy m q z.toHKMeasure =
        ∫ x, negPow q (measureDensity z.toHKMeasure m x) ∂m := by
      unfold negPowerEnergy negPow; rw [integral_neg]
    rw [hE_eq η, hE_eq ν, ← integral_sub hiη hiν]
    calc ∫ x, (negPow q (measureDensity η.toHKMeasure m x) -
            negPow q (measureDensity ν.toHKMeasure m x)) ∂m
        ≤ ∫ x, (e * ((s_real / (m B).toReal) * B.indicator (fun _ ↦ (1 : ℝ)) x) +
            (1 - (1 - s_real) ^ q) * measureDensity ν.toHKMeasure m x ^ q) ∂m :=
          integral_mono_ae (hiη.sub hiν)
            ((hlin_B.const_mul e).add ((integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).const_mul _))
            hpoint_E
      _ = e * ((s_real / (m B).toReal) * (m B).toReal) +
            (1 - (1 - s_real) ^ q) * (-negPowerEnergy m q ν.toHKMeasure) := by
          rw [integral_add (hlin_B.const_mul e)
              ((integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul,
            integral_indicator hB, setIntegral_const, smul_eq_mul, mul_one]
          unfold negPowerEnergy; rw [neg_neg]; rfl
      _ = e * s_real + (1 - (1 - s_real) ^ q) * (-negPowerEnergy m q ν.toHKMeasure) := by
          rw [div_mul_cancel₀ _ hmB_pos.ne']
      _ ≤ e * s_real + (1 - (1 - s_real) ^ q) * V ^ (1 - q) := by
          have h1m : 0 ≤ 1 - (1 - s_real) ^ q :=
            sub_nonneg.mpr (Real.rpow_le_one (by linarith) (by linarith) hq0.le)
          nlinarith
  have hmin_real : negPowerEnergy m q ν.toHKMeasure + dist μ ν ^ 2 / (2 * τ) ≤
      negPowerEnergy m q η.toHKMeasure + dist μ η ^ 2 / (2 * τ) := by
    have h := hstep η
    simp only [mmFunctional, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact h
  have hsum_nn : 0 ≤ -Real.log (1 - s_real) / (2 * τ) +
      e * s_real + (1 - (1 - s_real) ^ q) * V ^ (1 - q) := by
    have h1 : (dist μ η ^ 2 - dist μ ν ^ 2) / (2 * τ) =
        dist μ η ^ 2 / (2 * τ) - dist μ ν ^ 2 / (2 * τ) := sub_div _ _ _
    linarith
  have hdiv_nn : 0 ≤ (-Real.log (1 - s_real) / s_real) / (2 * τ) + e +
      ((1 - (1 - s_real) ^ q) / s_real) * V ^ (1 - q) := by
    have hrew : -Real.log (1 - s_real) / (2 * τ) + e * s_real +
        (1 - (1 - s_real) ^ q) * V ^ (1 - q) =
        s_real * ((-Real.log (1 - s_real) / s_real) / (2 * τ) + e +
          ((1 - (1 - s_real) ^ q) / s_real) * V ^ (1 - q)) := by
      field_simp [hs_pos.ne', hτ.ne']
    rw [hrew] at hsum_nn
    exact nonneg_of_mul_nonneg_right hsum_nn hs_pos
  linarith

private theorem sqrt_one_add_sub_one_le_half {s : ℝ} (hs : 0 ≤ s) :
    Real.sqrt (1 + s) - 1 ≤ s / 2 := by
  have h1 : Real.sqrt (1 + s) ≤ 1 + s / 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  linarith

private def posPerturbEta {X : Type*} [MeasurableSpace X]
    (ν : SHKMeasure X) (αm : FiniteMeasure X) (h_nn t : ℝ≥0) : HKMeasure X :=
  ⟨ν.toHKMeasure.toFiniteMeasure + ((1 - t ^ 2) * h_nn ^ 2) • αm⟩

open Classical in
private def posPerturbNu {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ν : SHKMeasure X) (αm : FiniteMeasure X) (h_nn t : ℝ≥0) : SHKMeasure X :=
  if (posPerturbEta ν αm h_nn t).toFiniteMeasure ≠ 0 then
    ⟨(posPerturbEta ν αm h_nn t).toFiniteMeasure.normalize⟩
  else ν

private theorem posPerturbNu_eq {X : Type*} [MeasurableSpace X] [Nonempty X]
    (ν : SHKMeasure X) (αm : FiniteMeasure X) (h_nn t : ℝ≥0)
    (hne : (posPerturbEta ν αm h_nn t).toFiniteMeasure ≠ 0) :
    posPerturbNu ν αm h_nn t = ⟨(posPerturbEta ν αm h_nn t).toFiniteMeasure.normalize⟩ := by
  unfold posPerturbNu
  exact ite_eq_left_of_eq_true _ _ (eq_true hne)

private theorem posPerturbEta_mass {X : Type*} [MeasurableSpace X]
    (ν : SHKMeasure X) (αm : FiniteMeasure X) (h_nn t : ℝ≥0) (ht : t ≤ 1) :
    (((posPerturbEta ν αm h_nn t).toFiniteMeasure : Measure X) univ).toReal =
      1 + (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ) ∧
    (posPerturbEta ν αm h_nn t).toFiniteMeasure ≠ 0 := by
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht
  have hmass : (((posPerturbEta ν αm h_nn t).toFiniteMeasure : Measure X) univ).toReal =
      1 + (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ) := by
    unfold posPerturbEta
    rw [FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul, Measure.add_apply,
      Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
      ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.coe_toReal, hν_mass, NNReal.coe_mul, NNReal.coe_sub ht₂,
      NNReal.coe_one, NNReal.coe_pow, NNReal.coe_pow]
    rfl
  refine ⟨hmass, fun hzero ↦ ?_⟩
  have h0 : (((posPerturbEta ν αm h_nn t).toFiniteMeasure : Measure X) univ).toReal = 0 := by
    rw [hzero]; simp
  have hs_nn : 0 ≤ (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr (pow_le_one₀ t.coe_nonneg ht)) (sq_nonneg _))
      αm.mass.coe_nonneg
  linarith

private theorem posPerturb_tendsto_dist {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    (μ ν : SHKMeasure X) (αm : FiniteMeasure X) (h_nn : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 ↦ dist μ (posPerturbNu ν αm h_nn t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (dist μ ν)) := by
  let θ := dist μ ν
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ ν
  have hμ_mass : ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (μ.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hhk_θ : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 = 2 - 2 * Real.cos θ := by
    have hle : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
      have h1 := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
      rw [hμ_mass, hν_mass] at h1; linarith
    have hc : Real.cos θ = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by
      dsimp only [θ]
      rw [SHKMeasure.dist_eq_arccos, Real.cos_arccos]
      · linarith
      · linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)]
    linarith
  let s_fn (t : ℝ≥0) : ℝ := (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ)
  have hcoe_lim : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) :=
    (NNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds
  have hs_lim : Tendsto s_fn (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hcoe_lim.pow 2)).mul_const
      ((h_nn : ℝ) ^ 2)).mul_const (αm.mass : ℝ)
    simpa [s_fn] using h1
  have hdist_η_ν : ∀ t : ℝ≥0, t ≤ 1 →
      hkDistance (posPerturbEta ν αm h_nn t) ν.toHKMeasure ≤ Real.sqrt (s_fn t) := by
    intro t ht
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht
    have hsq : hkDistance (posPerturbEta ν αm h_nn t) ν.toHKMeasure ^ 2 ≤ s_fn t := by
      have hadd := hkDistance_sq_add_le ν.toHKMeasure ν.toHKMeasure ⟨((1 - t ^ 2) * h_nn ^ 2) • αm⟩ ⟨0⟩
      dsimp only at hadd
      rw [add_zero, hkDistance_self, zero_pow two_ne_zero, zero_add, hkDistance_zero_right_sq] at hadd
      have hmass_add : (((((1 - t ^ 2) * h_nn ^ 2) • αm : FiniteMeasure X) : Measure X) univ).toReal = s_fn t := by
        rw [FiniteMeasure.toMeasure_smul, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul,
          ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_mul, NNReal.coe_sub ht₂,
          NNReal.coe_one, NNReal.coe_pow, NNReal.coe_pow]
        rfl
      simpa only [posPerturbEta, hmass_add] using hadd
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (hkDistance_nonneg _ _)] at hrt
  have hhk_lim : Tendsto (fun t : ℝ≥0 ↦ hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t))
      (𝓝[<] (1 : ℝ≥0)) (𝓝 (hkDistance μ.toHKMeasure ν.toHKMeasure)) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hrt_lim : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (s_fn t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using hs_lim.sqrt
    filter_upwards [self_mem_nhdsWithin, hrt_lim.eventually (gt_mem_nhds hδ)] with t ht hlt
    have htri1 := hkDistance_triangle μ.toHKMeasure ν.toHKMeasure (posPerturbEta ν αm h_nn t)
    have htri2 := hkDistance_triangle μ.toHKMeasure (posPerturbEta ν αm h_nn t) ν.toHKMeasure
    rw [hkDistance_comm ν.toHKMeasure (posPerturbEta ν αm h_nn t)] at htri1
    rw [Real.dist_eq, abs_lt]
    have hd := hdist_η_ν t ht.le
    constructor <;> linarith
  have hcos_lim : Tendsto (fun t : ℝ≥0 ↦ Real.cos (dist μ (posPerturbNu ν αm h_nn t)))
      (𝓝[<] (1 : ℝ≥0)) (𝓝 (Real.cos θ)) := by
    have hrhs : Tendsto (fun t : ℝ≥0 ↦
        (1 + (1 + s_fn t) - hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2) /
          (2 * Real.sqrt (1 + s_fn t))) (𝓝[<] (1 : ℝ≥0)) (𝓝 (Real.cos θ)) := by
      have h1ps := (tendsto_const_nhds (x := (1 : ℝ))).add hs_lim
      have hnum := ((tendsto_const_nhds (x := (1 : ℝ))).add h1ps).sub (hhk_lim.pow 2)
      have hden := (tendsto_const_nhds (x := (2 : ℝ))).mul h1ps.sqrt
      have hdiv := hnum.div hden (by norm_num)
      have hval : (1 + (1 + (0 : ℝ)) - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2) /
          (2 * Real.sqrt (1 + 0)) = Real.cos θ := by rw [hhk_θ]; norm_num
      rwa [hval] at hdiv
    refine hrhs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hmass, hne⟩ := posPerturbEta_mass ν αm h_nn t ht.le
    rw [posPerturbNu_eq ν αm h_nn t hne]
    have hnorm := SHKMeasure.cos_dist_normalize μ (posPerturbEta ν αm h_nn t) hne
    rw [hmass] at hnorm
    exact hnorm.symm
  have h1 := (Real.continuous_arccos.tendsto (Real.cos θ)).comp hcos_lim
  have h2 : Real.arccos (Real.cos θ) = θ :=
    Real.arccos_cos hθ0 (hθpi.trans (by linarith [Real.pi_pos]))
  rw [h2] at h1
  refine h1.congr' (Eventually.of_forall fun t ↦ ?_)
  exact Real.arccos_cos dist_nonneg
    ((SHKMeasure.sphere.dist_le_pi_div_two μ (posPerturbNu ν αm h_nn t)).trans
      (by linarith [Real.pi_pos]))

private theorem posPerturb_dist_bound {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X] [Nonempty X]
    {μ ν : SHKMeasure X} {αm βm αR βR : FiniteMeasure X}
    (hsrc : αR + αm = μ.toProbabilityMeasure.toFiniteMeasure)
    (htgt : βR + βm = ν.toProbabilityMeasure.toFiniteMeasure)
    (hsplit : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 =
      hkDistance ⟨αR⟩ ⟨βR⟩ ^ 2 + hkDistance ⟨αm⟩ ⟨βm⟩ ^ 2)
    (hα_pos : 0 < (αm.mass : ℝ)) {τ : ℝ} (hτ : 0 < τ)
    (h_nn t : ℝ≥0) (ht1 : t < 1) :
    let θ := dist μ ν
    let s_t := (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ)
    let q_rat := Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) / (αm.mass : ℝ)
    ((dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ)) /
        ((1 - (t : ℝ)) * (αm.mass : ℝ)) ≤
      (τ * shkSinc (dist μ (posPerturbNu ν αm h_nn t)))⁻¹ * (Real.sqrt (1 + s_t))⁻¹ *
        (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) := by
  intro θ s_t q_rat
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ ν
  have hμ_mass : ((μ.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (μ.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hhk_θ : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 = 2 - 2 * Real.cos θ := by
    have hle : hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 ≤ 2 := by
      have h1 := hkDistance_sq_le_mass_add μ.toHKMeasure ν.toHKMeasure
      rw [hμ_mass, hν_mass] at h1; linarith
    have hc : Real.cos θ = 1 - hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 / 2 := by
      dsimp only [θ]
      rw [SHKMeasure.dist_eq_arccos, Real.cos_arccos]
      · linarith
      · linarith [sq_nonneg (hkDistance μ.toHKMeasure ν.toHKMeasure)]
    linarith
  have ht1R : (t : ℝ) < 1 := ht1
  have hden_pos : 0 < (1 - (t : ℝ)) * (αm.mass : ℝ) := mul_pos (sub_pos.mpr ht1R) hα_pos
  have hst_nn : 0 ≤ s_t :=
    mul_nonneg (mul_nonneg (by nlinarith [t.coe_nonneg]) (sq_nonneg _)) hα_pos.le
  have h1ps_pos : 0 < 1 + s_t := by linarith
  obtain ⟨hmass, hne⟩ := posPerturbEta_mass ν αm h_nn t ht1.le
  have hφt0 : 0 ≤ dist μ (posPerturbNu ν αm h_nn t) := dist_nonneg
  have hφtpi : dist μ (posPerturbNu ν αm h_nn t) ≤ Real.pi / 2 :=
    SHKMeasure.sphere.dist_le_pi_div_two μ (posPerturbNu ν αm h_nn t)
  have hsinc_t_pos : 0 < shkSinc (dist μ (posPerturbNu ν αm h_nn t)) := shkSinc_pos hφt0 hφtpi
  have hconv := half_sq_sub_le_inv_shkSinc_mul_cos_sub hθ0 hθpi hφt0 hφtpi
  have hgain := hkDistance_sq_gain_add_source_of_split hsrc htgt hsplit h_nn ht1.le
  have hcos_t : Real.cos (dist μ (posPerturbNu ν αm h_nn t)) =
      (1 + (1 + s_t) - hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2) /
        (2 * Real.sqrt (1 + s_t)) := by
    rw [posPerturbNu_eq ν αm h_nn t hne]
    have hnorm := SHKMeasure.cos_dist_normalize μ (posPerturbEta ν αm h_nn t) hne
    rwa [hmass] at hnorm
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hθpi⟩
  have hrt_s : Real.sqrt (1 + s_t) - 1 ≤ s_t / 2 := sqrt_one_add_sub_one_le_half hst_nn
  have hcos_diff : Real.cos θ - Real.cos (dist μ (posPerturbNu ν αm h_nn t)) ≤
      ((1 - (t : ℝ)) * (αm.mass : ℝ)) * (Real.sqrt (1 + s_t))⁻¹ *
        (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) := by
    rw [hcos_t]
    have hrt_pos : 0 < Real.sqrt (1 + s_t) := Real.sqrt_pos.mpr h1ps_pos
    have hnum_le : 2 * Real.cos θ * Real.sqrt (1 + s_t) -
        (1 + (1 + s_t) - hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2) ≤
        2 * ((1 - (t : ℝ)) * (αm.mass : ℝ)) *
          (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) := by
      have h1 : 2 * Real.cos θ * (Real.sqrt (1 + s_t) - 1) ≤ Real.cos θ * s_t := by nlinarith
      have h2 : (1 - (t : ℝ) ^ 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2) * (αm.mass : ℝ) -
          2 * (1 - (t : ℝ)) * Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) ≤
          hkDistance μ.toHKMeasure ν.toHKMeasure ^ 2 -
            hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2 := hgain
      have hq_mul : (αm.mass : ℝ) * q_rat = Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) := by
        dsimp only [q_rat]; exact mul_div_cancel₀ _ hα_pos.ne'
      have hid : 2 * ((1 - (t : ℝ)) * (αm.mass : ℝ)) *
          (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) =
          2 * (1 - (t : ℝ)) * Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) -
            (1 - (t : ℝ) ^ 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ) * (αm.mass : ℝ) := by
        calc _ = 2 * (1 - (t : ℝ)) * ((αm.mass : ℝ) * q_rat) -
                (1 - (t : ℝ)) * (1 + (t : ℝ)) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ) *
                  (αm.mass : ℝ) := by ring
          _ = _ := by rw [hq_mul]; ring
      rw [hid]
      have hs_eq : s_t = (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ) := rfl
      linarith [h1, h2, hhk_θ, hs_eq]
    have hdiv := div_le_div_of_nonneg_right hnum_le (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (1 + s_t))
    have hL : Real.cos θ - (1 + (1 + s_t) - hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2) /
        (2 * Real.sqrt (1 + s_t)) =
        (2 * Real.cos θ * Real.sqrt (1 + s_t) -
          (1 + (1 + s_t) - hkDistance μ.toHKMeasure (posPerturbEta ν αm h_nn t) ^ 2)) /
          (2 * Real.sqrt (1 + s_t)) := by field_simp [hrt_pos.ne']
    have hR : 2 * ((1 - (t : ℝ)) * (αm.mass : ℝ)) *
        (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) /
          (2 * Real.sqrt (1 + s_t)) =
        ((1 - (t : ℝ)) * (αm.mass : ℝ)) * (Real.sqrt (1 + s_t))⁻¹ *
          (q_rat - ((1 + (t : ℝ)) / 2) * (2 * (h_nn : ℝ) - (h_nn : ℝ) ^ 2 * Real.cos θ)) := by
      field_simp [hrt_pos.ne']
    linarith
  have h1 : (dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ) ≤
      (τ * shkSinc (dist μ (posPerturbNu ν αm h_nn t)))⁻¹ *
        (Real.cos θ - Real.cos (dist μ (posPerturbNu ν αm h_nn t))) := by
    have hmul := mul_le_mul_of_nonneg_left hconv (inv_pos.mpr hτ).le
    have hL : τ⁻¹ * ((dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / 2) =
        (dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ) := by field_simp [hτ.ne']
    have hR : τ⁻¹ * ((shkSinc (dist μ (posPerturbNu ν αm h_nn t)))⁻¹ *
        (Real.cos θ - Real.cos (dist μ (posPerturbNu ν αm h_nn t)))) =
        (τ * shkSinc (dist μ (posPerturbNu ν αm h_nn t)))⁻¹ *
          (Real.cos θ - Real.cos (dist μ (posPerturbNu ν αm h_nn t))) := by
      rw [mul_inv_rev]; ring
    linarith
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hcos_diff (inv_pos.mpr (mul_pos hτ hsinc_t_pos)).le)
  rw [div_le_iff₀ hden_pos]
  refine h2.trans_eq ?_
  ring

private theorem posPerturb_energy_bound {X : Type*} [MeasurableSpace X] [Nonempty X]
    (m : Measure X) [IsFiniteMeasure m] {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {ν : SHKMeasure X} {αm : FiniteMeasure X} (hα_pos : 0 < (αm.mass : ℝ))
    (hα_ac : αm.toMeasure ≪ m) {ξ M : ℝ≥0} {b : ℝ} (hb : 0 < b)
    (hα_dens : ∀ᵐ x ∂m, measureDensity ⟨αm⟩ m x ≤
      (M : ℝ) * {x | measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) x)
    (h_nn t : ℝ≥0) (hh_pos : 0 < (h_nn : ℝ)) (ht1 : t < 1)
    (hband_t : (ξ : ℝ) + ((1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 /
      (1 + (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ))) * (M : ℝ) ≤ b) :
    let V := (m univ).toReal
    let s_t := (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 * (αm.mass : ℝ)
    let ε_t := s_t / (1 + s_t)
    (negPowerEnergy m q (posPerturbNu ν αm h_nn t).toHKMeasure -
        negPowerEnergy m q ν.toHKMeasure) / ((1 - (t : ℝ)) * (αm.mass : ℝ)) ≤
      ((1 + (t : ℝ)) * (h_nn : ℝ) ^ 2 / (1 + s_t)) *
        ((-q * b ^ (q - 1)) + ((1 - (1 - ε_t) ^ q) / ε_t) * V ^ (1 - q)) := by
  intro V s_t ε_t
  let e : ℝ := -q * b ^ (q - 1)
  let B : Set X := {x | measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ)}
  have hν_mass : ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal = 1 := by
    change (ν.toProbabilityMeasure : Measure X).real univ = 1; simp
  have hE_holder : -negPowerEnergy m q ν.toHKMeasure ≤ V ^ (1 - q) := by
    have h := negPowerEnergy_holder_lower m hq0 hq1 ν.toHKMeasure
    change -(V ^ (1 - q) * ((ν.toHKMeasure.toFiniteMeasure : Measure X) univ).toReal ^ q) ≤
      negPowerEnergy m q ν.toHKMeasure at h
    rw [hν_mass, Real.one_rpow, mul_one] at h
    linarith
  have ht1R : (t : ℝ) < 1 := ht1
  have hden_pos : 0 < (1 - (t : ℝ)) * (αm.mass : ℝ) := mul_pos (sub_pos.mpr ht1R) hα_pos
  have hst_pos : 0 < s_t :=
    mul_pos (mul_pos (by nlinarith [t.coe_nonneg]) (sq_pos_of_pos hh_pos)) hα_pos
  have h1ps_pos : 0 < 1 + s_t := by linarith
  have hε_pos : 0 < ε_t := div_pos hst_pos h1ps_pos
  have hε_lt1 : ε_t < 1 := (div_lt_one h1ps_pos).mpr (by linarith)
  obtain ⟨hmass, hne⟩ := posPerturbEta_mass ν αm h_nn t ht1.le
  have hnorm_smul : (posPerturbNu ν αm h_nn t).toHKMeasure =
      ⟨((posPerturbEta ν αm h_nn t).toFiniteMeasure.mass)⁻¹ •
        (posPerturbEta ν αm h_nn t).toFiniteMeasure⟩ := by
    rw [posPerturbNu_eq ν αm h_nn t hne]
    exact HKMeasure.equiv.injective
      ((posPerturbEta ν αm h_nn t).toFiniteMeasure.normalize_eq_inv_mass_smul_of_nonzero hne)
  let c_inv : ℝ≥0 := ((posPerturbEta ν αm h_nn t).toFiniteMeasure.mass)⁻¹
  let c_α : ℝ≥0 := c_inv * ((1 - t ^ 2) * h_nn ^ 2)
  have hc_inv_coe : (c_inv : ℝ) = 1 - ε_t := by
    have hm : ((posPerturbEta ν αm h_nn t).toFiniteMeasure.mass : ℝ) = 1 + s_t := hmass
    dsimp only [c_inv, ε_t]
    rw [NNReal.coe_inv, hm]
    field_simp [h1ps_pos.ne']
    ring
  have hc_α_coe : (c_α : ℝ) = (1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 / (1 + s_t) := by
    have ht₂ : t ^ 2 ≤ 1 := pow_le_one₀ zero_le ht1.le
    have hm : ((posPerturbEta ν αm h_nn t).toFiniteMeasure.mass : ℝ) = 1 + s_t := hmass
    dsimp only [c_α, c_inv]
    rw [NNReal.coe_mul, NNReal.coe_inv, hm, NNReal.coe_mul, NNReal.coe_sub ht₂,
      NNReal.coe_one, NNReal.coe_pow, NNReal.coe_pow]
    change (1 + s_t)⁻¹ * ((1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2) = _
    rw [div_eq_inv_mul]
  have hdens_νt : ∀ᵐ x ∂m, measureDensity (posPerturbNu ν αm h_nn t).toHKMeasure m x =
      (1 - ε_t) * measureDensity ν.toHKMeasure m x + (c_α : ℝ) * measureDensity ⟨αm⟩ m x := by
    have hmeas_eq : (posPerturbNu ν αm h_nn t).toHKMeasure.toFiniteMeasure.toMeasure =
        (c_inv • ν.toHKMeasure.toFiniteMeasure).toMeasure + (c_α • αm).toMeasure := by
      rw [hnorm_smul]
      change (c_inv • (ν.toHKMeasure.toFiniteMeasure + ((1 - t ^ 2) * h_nn ^ 2) • αm)).toMeasure = _
      rw [smul_add, smul_smul]; rfl
    have h1 := Measure.rnDeriv_add' (c_inv • ν.toHKMeasure.toFiniteMeasure).toMeasure (c_α • αm).toMeasure m
    have h2 := Measure.rnDeriv_smul_left ν.toHKMeasure.toFiniteMeasure.toMeasure m c_inv
    have h3 := Measure.rnDeriv_smul_left αm.toMeasure m c_α
    filter_upwards [h1, h2, h3, Measure.rnDeriv_lt_top ν.toHKMeasure.toFiniteMeasure.toMeasure m,
      Measure.rnDeriv_lt_top αm.toMeasure m] with x h1x h2x h3x hlt1 hlt2
    change ((posPerturbNu ν αm h_nn t).toHKMeasure.toFiniteMeasure.toMeasure.rnDeriv m x).toReal = _
    rw [hmeas_eq, h1x, Pi.add_apply, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul,
      h2x, h3x, Pi.smul_apply, Pi.smul_apply, ENNReal.smul_def, ENNReal.smul_def,
      smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt1.ne)
        (ENNReal.mul_ne_top ENNReal.coe_ne_top hlt2.ne),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal, hc_inv_coe]
    rfl
  have hpt_E : ∀ᵐ x ∂m,
      negPow q (measureDensity (posPerturbNu ν αm h_nn t).toHKMeasure m x) -
        negPow q (measureDensity ν.toHKMeasure m x) ≤
        e * ((c_α : ℝ) * measureDensity ⟨αm⟩ m x) +
          (1 - (1 - ε_t) ^ q) * measureDensity ν.toHKMeasure m x ^ q := by
    filter_upwards [hdens_νt, hα_dens] with x hx hαx
    rw [hx]
    have hhom : negPow q ((1 - ε_t) * measureDensity ν.toHKMeasure m x) -
        negPow q (measureDensity ν.toHKMeasure m x) =
        (1 - (1 - ε_t) ^ q) * measureDensity ν.toHKMeasure m x ^ q := by
      dsimp only [negPow]
      rw [Real.mul_rpow (by linarith) (measureDensity_nonneg ν.toHKMeasure m x)]
      ring
    by_cases hxB : x ∈ B
    · change measureDensity ⟨αm⟩ m x ≤ (M : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) x at hαx
      simp only [Set.indicator_of_mem hxB, mul_one] at hαx
      have hbase_nn : 0 ≤ (1 - ε_t) * measureDensity ν.toHKMeasure m x :=
        mul_nonneg (by linarith) (measureDensity_nonneg ν.toHKMeasure m x)
      have hbase_le : (1 - ε_t) * measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ) :=
        (mul_le_of_le_one_left (measureDensity_nonneg ν.toHKMeasure m x) (by linarith)).trans hxB
      have hadd_le : (c_α : ℝ) * measureDensity ⟨αm⟩ m x ≤
          ((1 - (t : ℝ) ^ 2) * (h_nn : ℝ) ^ 2 / (1 + s_t)) * (M : ℝ) := by
        rw [← hc_α_coe]
        exact mul_le_mul_of_nonneg_left hαx c_α.coe_nonneg
      have hslope := negPow_sub_le_deriv_mul hq0 hq1 hb hbase_nn
        (le_add_of_nonneg_right (mul_nonneg c_α.coe_nonneg (measureDensity_nonneg ⟨αm⟩ m x)))
        (by linarith [hband_t])
      have hdiff : (1 - ε_t) * measureDensity ν.toHKMeasure m x + (c_α : ℝ) * measureDensity ⟨αm⟩ m x -
          (1 - ε_t) * measureDensity ν.toHKMeasure m x = (c_α : ℝ) * measureDensity ⟨αm⟩ m x := by ring
      rw [hdiff] at hslope
      linarith
    · change measureDensity ⟨αm⟩ m x ≤ (M : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) x at hαx
      simp only [Set.indicator_of_notMem hxB, mul_zero] at hαx
      have h0 : measureDensity ⟨αm⟩ m x = 0 := le_antisymm hαx (measureDensity_nonneg ⟨αm⟩ m x)
      rw [h0, mul_zero, add_zero, mul_zero, zero_add]
      linarith
  have hα_int_eq : ∫ x, measureDensity ⟨αm⟩ m x ∂m = (αm.mass : ℝ) := by
    have h1 : ∫ x in univ, (αm.toMeasure.rnDeriv m x).toReal ∂m =
        (m.withDensity (αm.toMeasure.rnDeriv m)).real univ :=
      Measure.setIntegral_toReal_rnDeriv_eq_withDensity (μ := αm.toMeasure) (ν := m) univ
    rw [Measure.restrict_univ, Measure.withDensity_rnDeriv_eq αm.toMeasure m hα_ac] at h1
    exact h1
  have hi_νt : Integrable (fun x ↦ negPow q (measureDensity (posPerturbNu ν αm h_nn t).toHKMeasure m x)) m :=
    (integrable_negPowerMoment m hq0 hq1 (posPerturbNu ν αm h_nn t).toHKMeasure).neg
  have hi_ν : Integrable (fun x ↦ negPow q (measureDensity ν.toHKMeasure m x)) m :=
    (integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).neg
  have hi_α : Integrable (fun x ↦ (c_α : ℝ) * measureDensity ⟨αm⟩ m x) m :=
    (Measure.integrable_toReal_rnDeriv (μ := αm.toMeasure) (ν := m)).const_mul _
  have hE_eq (z : SHKMeasure X) : negPowerEnergy m q z.toHKMeasure =
      ∫ x, negPow q (measureDensity z.toHKMeasure m x) ∂m := by
    unfold negPowerEnergy negPow; rw [integral_neg]
  have hdE_le : negPowerEnergy m q (posPerturbNu ν αm h_nn t).toHKMeasure -
      negPowerEnergy m q ν.toHKMeasure ≤ e * ε_t + (1 - (1 - ε_t) ^ q) * V ^ (1 - q) := by
    rw [hE_eq (posPerturbNu ν αm h_nn t), hE_eq ν, ← integral_sub hi_νt hi_ν]
    calc ∫ x, (negPow q (measureDensity (posPerturbNu ν αm h_nn t).toHKMeasure m x) -
            negPow q (measureDensity ν.toHKMeasure m x)) ∂m
        ≤ ∫ x, (e * ((c_α : ℝ) * measureDensity ⟨αm⟩ m x) +
            (1 - (1 - ε_t) ^ q) * measureDensity ν.toHKMeasure m x ^ q) ∂m :=
          integral_mono_ae (hi_νt.sub hi_ν)
            ((hi_α.const_mul e).add ((integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).const_mul _))
            hpt_E
      _ = e * ((c_α : ℝ) * (αm.mass : ℝ)) +
            (1 - (1 - ε_t) ^ q) * (-negPowerEnergy m q ν.toHKMeasure) := by
          rw [integral_add (hi_α.const_mul e)
              ((integrable_negPowerMoment m hq0 hq1 ν.toHKMeasure).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, hα_int_eq]
          unfold negPowerEnergy; rw [neg_neg]
      _ = e * ε_t + (1 - (1 - ε_t) ^ q) * (-negPowerEnergy m q ν.toHKMeasure) := by
          congr 2
          rw [hc_α_coe]; dsimp only [ε_t, s_t]; ring
      _ ≤ e * ε_t + (1 - (1 - ε_t) ^ q) * V ^ (1 - q) := by
          have h1m : 0 ≤ 1 - (1 - ε_t) ^ q :=
            sub_nonneg.mpr (Real.rpow_le_one (by linarith) (by linarith) hq0.le)
          nlinarith
  have hdiv := div_le_div_of_nonneg_right hdE_le hden_pos.le
  refine hdiv.trans_eq ?_
  have hε_ratio : ε_t / ((1 - (t : ℝ)) * (αm.mass : ℝ)) =
      (1 + (t : ℝ)) * (h_nn : ℝ) ^ 2 / (1 + s_t) := by
    dsimp only [ε_t, s_t]
    have hfac : 1 - (t : ℝ) ^ 2 = (1 - (t : ℝ)) * (1 + (t : ℝ)) := by ring
    rw [hfac]
    field_simp [h1ps_pos.ne', (sub_pos.mpr ht1R).ne', hα_pos.ne']
  rw [← hε_ratio]
  field_simp [hden_pos.ne', hε_pos.ne']
  dsimp only [e]; ring

/-- `[on actual measures]` **D2–D3 Theorem 3.2(2), `c_min > 0` with the homogeneous
constant `M_E = q * V ^ (1 - q)`:** on any Polish space with finite reference `m`,
for `0 < q < 1`, `τ > 0`, `μ ≪ m` satisfying `c_min • m ≤ μ` (`c_min > 0`), and an exact `SHK`
minimizing step `IsMMStep (negPowerEnergy m q) τ μ ν`, any `b > 0` with
`-q * b ^ (q - 1) + q * V ^ (1 - q) < 0` and
`Real.sqrt b * (1 + 2 * τ * (-q * b ^ (q - 1) + q * V ^ (1 - q))) < Real.sqrt c_min`
gives `ν ≪ m` and `∀ᵐ x ∂m, b ≤ measureDensity ν.toHKMeasure m x`. -/
theorem shk_negPower_oneStep_lower_positive {X : Type*} [MeasurableSpace X] [MetricSpace X]
    [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
    (m : Measure X) [IsFiniteMeasure m] {q τ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hτ : 0 < τ) {μ ν : SHKMeasure X} (hμac : μ.toProbabilityMeasure.toMeasure ≪ m)
    (hstep : IsMMStep (fun z : SHKMeasure X ↦ (negPowerEnergy m q z.toHKMeasure : EReal)) τ μ ν)
    {c_min : ℝ≥0} (hc_pos : 0 < (c_min : ℝ))
    (hμc : c_min • m ≤ μ.toProbabilityMeasure.toMeasure)
    {b : ℝ} (hb : 0 < b)
    (hsub_neg : -q * b ^ (q - 1) + q * (m univ).toReal ^ (1 - q) < 0)
    (hstrict : Real.sqrt b * (1 + 2 * τ * (-q * b ^ (q - 1) + q * (m univ).toReal ^ (1 - q))) <
      Real.sqrt (c_min : ℝ)) :
    ν.toProbabilityMeasure.toMeasure ≪ m ∧
      ∀ᵐ x ∂m, b ≤ measureDensity ν.toHKMeasure m x := by
  let V : ℝ := (m univ).toReal
  have hE : IsEnergyDensity (negPow q) := isEnergyDensity_neg_rpow hq0 hq1.le
  have hstep_rel : IsMMStep (fun z : SHKMeasure X ↦
      relaxedEnergy (negPow q) hE m z.toHKMeasure
        (energyNegative_ne_top_of_finite_reference hE m z.toHKMeasure)) τ μ ν := by
    simpa only [← negPowerEnergy_eq_relaxedEnergy m hq0 hq1] using hstep
  have hνac : ν.toProbabilityMeasure.toMeasure ≪ m := cp_nouphill_ac_shk m hE hτ μ ν hμac hstep_rel
  refine ⟨hνac, ?_⟩
  let e : ℝ := -q * b ^ (q - 1)
  let a : ℝ := -(2 * τ * (e + q * V ^ (1 - q)))
  have ha_pos : 0 < a := by dsimp only [a, e]; nlinarith
  let h : ℝ := if a < 1 then (1 - a)⁻¹ else Real.sqrt (b / (c_min : ℝ)) + 1
  have hh_pos : 0 < h := by
    dsimp only [h]
    split_ifs with ha1
    · exact inv_pos.mpr (by linarith)
    · positivity
  have hb_lt_h2c : b < h ^ 2 * (c_min : ℝ) := by
    dsimp only [h]
    split_ifs with ha1
    · have h1ma : 0 < 1 - a := by linarith
      have hstr' : Real.sqrt b * (1 - a) < Real.sqrt (c_min : ℝ) := by
        have : 1 + 2 * τ * (e + q * V ^ (1 - q)) = 1 - a := by dsimp only [a]; ring
        rwa [this] at hstrict
      have hrt : Real.sqrt b < (1 - a)⁻¹ * Real.sqrt (c_min : ℝ) := by
        rw [inv_mul_eq_div, lt_div_iff₀ h1ma]; linarith
      have hsq := pow_lt_pow_left₀ hrt (Real.sqrt_nonneg b) two_ne_zero
      rw [Real.sq_sqrt hb.le, mul_pow, Real.sq_sqrt hc_pos.le] at hsq
      exact hsq
    · have hrt_lt : Real.sqrt (b / (c_min : ℝ)) < Real.sqrt (b / (c_min : ℝ)) + 1 := lt_add_one _
      have hsq := pow_lt_pow_left₀ hrt_lt (Real.sqrt_nonneg _) two_ne_zero
      rw [Real.sq_sqrt (div_nonneg hb.le hc_pos.le)] at hsq
      have hmul := mul_lt_mul_of_pos_right hsq hc_pos
      rwa [div_mul_cancel₀ _ hc_pos.ne'] at hmul
  have hh_trig : ∀ θ : ℝ, 0 ≤ θ → θ ≤ Real.pi / 2 →
      h ^ 2 * (Real.cos θ - a * shkSinc θ) ≤ h := by
    intro θ hθ0 hθpi
    have htr := cos_sub_mul_shkSinc_le hθ0 hθpi ha_pos.le
    dsimp only [h]
    split_ifs with ha1
    · have h1 := htr.1 ha1.le
      have hinv : (1 - a)⁻¹ * (1 - a) = 1 := inv_mul_cancel₀ (by linarith)
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - a)⁻¹)
      have h3 : (1 - a)⁻¹ ^ 2 * (1 - a) = (1 - a)⁻¹ := by
        rw [sq, mul_assoc, hinv, mul_one]
      linarith
    · push Not at ha1
      have h1 := htr.2 ha1
      have h2 : (Real.sqrt (b / (c_min : ℝ)) + 1) ^ 2 * (Real.cos θ - a * shkSinc θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h1
      linarith [show 0 < Real.sqrt (b / (c_min : ℝ)) + 1 by positivity]
  apply ae_lower_of_level_null' m (measureDensity_nonneg ν.toHKMeasure m) hb
  intro ξ hξ
  by_contra hpos
  obtain ⟨o, _⟩ := nonempty_of_measure_ne_zero hpos
  let _ : Nonempty X := ⟨o⟩
  obtain ⟨Pplan, hPlan, hphys⟩ := exists_sphericalPlan_attaining_hkCostInf μ.toHKMeasure ν.toHKMeasure
  have hopt := hPlan.1.halfCost_eq_of_optimal hphys
  have hdown := cp_nouphill_plan_shk m hE hτ hμac hstep_rel hPlan.1 hopt o Filter.EventuallyEq.rfl
  have hrt_lt_h : Real.sqrt ((ξ : ℝ) / (c_min : ℝ)) < h := by
    have h1 : (ξ : ℝ) / (c_min : ℝ) < h ^ 2 := (div_lt_iff₀ hc_pos).mpr (hξ.trans hb_lt_h2c)
    have h2 := Real.sqrt_lt_sqrt (div_nonneg ξ.coe_nonneg hc_pos.le) h1
    rwa [Real.sqrt_sq hh_pos.le] at h2
  let k_real : ℝ := (Real.sqrt ((ξ : ℝ) / (c_min : ℝ)) + h) / 2
  have hk_gt_rt : Real.sqrt ((ξ : ℝ) / (c_min : ℝ)) < k_real := by dsimp only [k_real]; linarith
  have hk_lt_h : k_real < h := by dsimp only [k_real]; linarith
  have hk_pos : 0 < k_real := lt_of_le_of_lt (Real.sqrt_nonneg _) hk_gt_rt
  let k : ℝ≥0 := ⟨k_real, hk_pos.le⟩
  have hgap : ξ < k ^ 2 * c_min := by
    have hsq := pow_lt_pow_left₀ hk_gt_rt (Real.sqrt_nonneg _) two_ne_zero
    rw [Real.sq_sqrt (div_nonneg ξ.coe_nonneg hc_pos.le)] at hsq
    have hmul := mul_lt_mul_of_pos_right hsq hc_pos
    rw [div_mul_cancel₀ _ hc_pos.ne'] at hmul
    exact_mod_cast hmul
  obtain ⟨M, S, hS, hα_pos_raw, hratio_raw, hα_le_raw⟩ :=
    hPlan.1.exists_lower_density_cut m hμac hνac o hdown hμc hgap hpos
  obtain ⟨αm, βm, αR, βR, hsrc, htgt, hcut, _, _, _, _, _, hsplit⟩ :=
    hPlan.1.split_halfOptimal hopt hS
  rw [hcut.1] at hα_pos_raw hratio_raw hα_le_raw
  rw [hcut.2] at hratio_raw
  have hα_pos : 0 < (αm.mass : ℝ) := hα_pos_raw
  have hratio : (βm.mass : ℝ) < k_real ^ 2 * (αm.mass : ℝ) := hratio_raw
  have hrt_ratio : Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) / (αm.mass : ℝ) < k_real := by
    have h1 : Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) < k_real * (αm.mass : ℝ) := by
      have hmul := mul_lt_mul_of_pos_left hratio hα_pos
      have hsq := Real.sqrt_lt_sqrt (mul_nonneg hα_pos.le βm.mass.coe_nonneg) hmul
      rwa [show (αm.mass : ℝ) * (k_real ^ 2 * (αm.mass : ℝ)) = (k_real * (αm.mass : ℝ)) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg hk_pos.le hα_pos.le)] at hsq
    exact (div_lt_iff₀ hα_pos).mpr h1
  let B : Set X := {x | measureDensity ν.toHKMeasure m x ≤ (ξ : ℝ)}
  have hB : MeasurableSet B := measurableSet_le (measureDensity_measurable ν.toHKMeasure m) measurable_const
  have hα_ac : αm.toMeasure ≪ m :=
    hα_le_raw.absolutelyContinuous.trans (Measure.restrict_le_self.absolutelyContinuous.smul_left M)
  have hα_dens : ∀ᵐ x ∂m, measureDensity ⟨αm⟩ m x ≤ (M : ℝ) * B.indicator (fun _ ↦ (1 : ℝ)) x := by
    have hRN : αm.toMeasure.rnDeriv m ≤ᵐ[m] fun x ↦ (M : ℝ≥0∞) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
      apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
      intro s hs _
      have h1 : ∫⁻ x in s, αm.toMeasure.rnDeriv m x ∂m ≤ αm.toMeasure s :=
        Measure.setLIntegral_rnDeriv_le s
      have h2 : αm.toMeasure s ≤ (M • m.restrict B) s := hα_le_raw s
      have h3 : (M • m.restrict B) s = ∫⁻ x in s, (M : ℝ≥0∞) * B.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂m := by
        rw [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, Measure.restrict_apply hs,
          lintegral_const_mul _ (measurable_const.indicator hB),
          lintegral_indicator hB, setLIntegral_const, Measure.restrict_apply hB, one_mul,
          inter_comm]
      exact (h1.trans h2).trans_eq h3
    filter_upwards [hRN] with x hx
    by_cases hxB : x ∈ B
    · simp only [Set.indicator_of_mem hxB, mul_one] at hx ⊢
      exact ENNReal.toReal_mono ENNReal.coe_ne_top hx
    · simp only [Set.indicator_of_notMem hxB, mul_zero] at hx ⊢
      have h0 : αm.toMeasure.rnDeriv m x = 0 := le_antisymm hx zero_le
      change (αm.toMeasure.rnDeriv m x).toReal ≤ 0
      rw [h0]; simp
  let θ := dist μ ν
  have hθ0 : 0 ≤ θ := dist_nonneg
  have hθpi : θ ≤ Real.pi / 2 := SHKMeasure.sphere.dist_le_pi_div_two μ ν
  have hsinc_pos : 0 < shkSinc θ := shkSinc_pos hθ0 hθpi
  let h_nn : ℝ≥0 := ⟨h, hh_pos.le⟩
  let s_fn (t : ℝ≥0) : ℝ := (1 - (t : ℝ) ^ 2) * h ^ 2 * (αm.mass : ℝ)
  let ε_fn (t : ℝ≥0) : ℝ := s_fn t / (1 + s_fn t)
  let q_rat : ℝ := Real.sqrt ((αm.mass : ℝ) * (βm.mass : ℝ)) / (αm.mass : ℝ)
  let F1 (t : ℝ≥0) : ℝ :=
    (τ * shkSinc (dist μ (posPerturbNu ν αm h_nn t)))⁻¹ * (Real.sqrt (1 + s_fn t))⁻¹ *
      (q_rat - ((1 + (t : ℝ)) / 2) * (2 * h - h ^ 2 * Real.cos θ))
  let F2 (t : ℝ≥0) : ℝ :=
    ((1 + (t : ℝ)) * h ^ 2 / (1 + s_fn t)) *
      (e + ((1 - (1 - ε_fn t) ^ q) / ε_fn t) * V ^ (1 - q))
  let L_lim : ℝ :=
    (τ * shkSinc θ)⁻¹ * (q_rat - (2 * h - h ^ 2 * Real.cos θ)) +
      2 * h ^ 2 * (e + q * V ^ (1 - q))
  have hL_neg : L_lim < 0 := by
    have hrew : L_lim = (τ * shkSinc θ)⁻¹ *
        (q_rat - 2 * h + h ^ 2 * (Real.cos θ - a * shkSinc θ)) := by
      dsimp only [L_lim, a]
      have hne : τ * shkSinc θ ≠ 0 := (mul_pos hτ hsinc_pos).ne'
      field_simp [hne]; ring
    rw [hrew]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr (mul_pos hτ hsinc_pos)) ?_
    have htr := hh_trig θ hθ0 hθpi
    linarith [hrt_ratio, hk_lt_h]
  have hcoe_lim : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (1 : ℝ)) :=
    (NNReal.continuous_coe.tendsto 1).mono_left nhdsWithin_le_nhds
  have hs_lim : Tendsto s_fn (𝓝[<] (1 : ℝ≥0)) (𝓝 0) := by
    have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hcoe_lim.pow 2)).mul_const (h ^ 2)).mul_const
      (αm.mass : ℝ)
    simpa [s_fn] using h1
  have hφ_lim : Tendsto (fun t : ℝ≥0 ↦ dist μ (posPerturbNu ν αm h_nn t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 θ) :=
    posPerturb_tendsto_dist μ ν αm h_nn
  have hF1_lim : Tendsto F1 (𝓝[<] (1 : ℝ≥0))
      (𝓝 ((τ * shkSinc θ)⁻¹ * (q_rat - (2 * h - h ^ 2 * Real.cos θ)))) := by
    have hsinc_t := (continuousAt_shkSinc θ).tendsto.comp hφ_lim
    have hinv1 := ((tendsto_const_nhds (x := τ)).mul hsinc_t).inv₀ (mul_pos hτ hsinc_pos).ne'
    have hsqrt : Tendsto (fun t : ℝ≥0 ↦ Real.sqrt (1 + s_fn t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hs_lim).sqrt
    have hinv2 : Tendsto (fun t : ℝ≥0 ↦ (Real.sqrt (1 + s_fn t))⁻¹) (𝓝[<] (1 : ℝ≥0)) (𝓝 1) := by
      simpa using hsqrt.inv₀ one_ne_zero
    have hhalf : Tendsto (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) / 2) (𝓝[<] (1 : ℝ≥0)) (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add hcoe_lim).div_const 2
      norm_num at h1; exact h1
    have hprod := (hinv1.mul hinv2).mul
      ((tendsto_const_nhds (x := q_rat)).sub
        (hhalf.mul (tendsto_const_nhds (x := 2 * h - h ^ 2 * Real.cos θ))))
    simpa [F1] using hprod
  have hε_lim_ne : Tendsto ε_fn (𝓝[<] (1 : ℝ≥0)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t : ℝ≥0 ↦ s_fn t / (1 + s_fn t)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (0 / (1 + 0))) :=
        hs_lim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hs_lim) (by norm_num)
      simpa [ε_fn] using h1
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hst : 0 < s_fn t :=
        mul_pos (mul_pos (by nlinarith [t.coe_nonneg, show (t : ℝ) < 1 from ht]) (sq_pos_of_pos hh_pos)) hα_pos
      exact (div_pos hst (by linarith)).ne'
  have hF2_lim : Tendsto F2 (𝓝[<] (1 : ℝ≥0)) (𝓝 (2 * h ^ 2 * (e + q * V ^ (1 - q)))) := by
    have hcoeff : Tendsto (fun t : ℝ≥0 ↦ (1 + (t : ℝ)) * h ^ 2 / (1 + s_fn t))
        (𝓝[<] (1 : ℝ≥0)) (𝓝 (2 * h ^ 2)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add hcoe_lim).mul_const (h ^ 2)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hs_lim) (by norm_num)
      have hv : ((1 : ℝ) + 1) * h ^ 2 / (1 + 0) = 2 * h ^ 2 := by ring
      rwa [hv] at h1
    have hquot : Tendsto (fun t : ℝ≥0 ↦ (1 - (1 - ε_fn t) ^ q) / ε_fn t) (𝓝[<] (1 : ℝ≥0)) (𝓝 q) :=
      (tendsto_one_sub_rpow_div q).comp hε_lim_ne
    exact hcoeff.mul ((tendsto_const_nhds (x := e)).add (hquot.mul_const (V ^ (1 - q))))
  have hF_neg : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), F1 t + F2 t < 0 :=
    (hF1_lim.add hF2_lim).eventually (gt_mem_nhds hL_neg)
  have hband_ev : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0),
      (ξ : ℝ) + ((1 - (t : ℝ) ^ 2) * h ^ 2 / (1 + s_fn t)) * (M : ℝ) ≤ b := by
    have hlim_b : Tendsto (fun t : ℝ≥0 ↦
        (ξ : ℝ) + ((1 - (t : ℝ) ^ 2) * h ^ 2 / (1 + s_fn t)) * (M : ℝ)) (𝓝[<] (1 : ℝ≥0)) (𝓝 (ξ : ℝ)) := by
      have h1 := ((((tendsto_const_nhds (x := (1 : ℝ))).sub (hcoe_lim.pow 2)).mul_const (h ^ 2)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add hs_lim) (by norm_num)).mul_const (M : ℝ)
      simpa using (tendsto_const_nhds (x := (ξ : ℝ))).add h1
    exact (hlim_b.eventually (gt_mem_nhds hξ)).mono fun _ ht ↦ ht.le
  have : NeBot (𝓝[<] (1 : ℝ≥0)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  have hlt_ev : ∀ᶠ t : ℝ≥0 in 𝓝[<] (1 : ℝ≥0), t < 1 := self_mem_nhdsWithin
  obtain ⟨t, ht1, hFt_neg, hband_t⟩ := (hlt_ev.and (hF_neg.and hband_ev)).exists
  have hden_pos : 0 < (1 - (t : ℝ)) * (αm.mass : ℝ) := mul_pos (sub_pos.mpr ht1) hα_pos
  have hD_bound : ((dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ)) /
      ((1 - (t : ℝ)) * (αm.mass : ℝ)) ≤ F1 t :=
    posPerturb_dist_bound hsrc htgt hsplit hα_pos hτ h_nn t ht1
  have hE_bound : (negPowerEnergy m q (posPerturbNu ν αm h_nn t).toHKMeasure -
      negPowerEnergy m q ν.toHKMeasure) / ((1 - (t : ℝ)) * (αm.mass : ℝ)) ≤ F2 t :=
    posPerturb_energy_bound m hq0 hq1 hα_pos hα_ac hb hα_dens h_nn t hh_pos ht1 hband_t
  have hmin_real : negPowerEnergy m q ν.toHKMeasure + dist μ ν ^ 2 / (2 * τ) ≤
      negPowerEnergy m q (posPerturbNu ν αm h_nn t).toHKMeasure +
        dist μ (posPerturbNu ν αm h_nn t) ^ 2 / (2 * τ) := by
    have h1 := hstep (posPerturbNu ν αm h_nn t)
    simp only [mmFunctional, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    exact h1
  have h0_le : 0 ≤ ((dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ)) /
      ((1 - (t : ℝ)) * (αm.mass : ℝ)) +
      (negPowerEnergy m q (posPerturbNu ν αm h_nn t).toHKMeasure - negPowerEnergy m q ν.toHKMeasure) /
        ((1 - (t : ℝ)) * (αm.mass : ℝ)) := by
    rw [← add_div]
    refine div_nonneg ?_ hden_pos.le
    have h1 : (dist μ (posPerturbNu ν αm h_nn t) ^ 2 - θ ^ 2) / (2 * τ) =
        dist μ (posPerturbNu ν αm h_nn t) ^ 2 / (2 * τ) - dist μ ν ^ 2 / (2 * τ) := sub_div _ _ _
    linarith
  linarith

end EVIPaper.E6
