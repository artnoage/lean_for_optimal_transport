module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib
public import EVIPaper.Sec2.Convexity
public import EVIPaper.Sec2.HK
public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.Consequences
public import EVIPaper.Sec4.Slopes

/-!
# Section 4.7: further one-dimensional examples (`ex:d1`)

Paper: `sec-examples.tex`, Proposition `ex:d1`.

Ported from `ExtraEnergies.lean` of an earlier development by codex and restated on the Sec4 quantities: for
`d = 1`, `Q = A` and `F_λ = A u (2E' - λ) + R (4A - R)` (`Qq_one`, `Fq_one`), and the
conclusion is the Sec2 `LMSCondition 1 λ E`, through `ex_reduced_sufficient`.

* (a) `arcE c = -arctan c`: `ex_d1_arctan` (constant `-2`), `isEnergyDensity_arcE`,
  `slopeZero_arcE` (`e₀ = -1`), `slopeInf_arcE` (`E'_∞ = 0`), `ex_d1_arctan_consequences`.
* (b) `sqE c = √(1+c²) - 1`: `ex_d1_sqrt` (constant `0`), `isEnergyDensity_sqE`,
  `slopeZero_sqE` (`e₀ = 0`), `slopeInf_sqE` (`E'_∞ = 1`), `ex_d1_sqrt_consequences`
  (constant `0` on `HK`, `-2` on `SHK`).
-/

@[expose] public section

namespace EVIPaper.Sec4

open Set Filter Topology
open EVIPaper.Sec2

/-! ### The reduced quantities in dimension one -/

section OneDim

variable {lam : ℝ} {E E1 E2 : ℝ → ℝ}

/-- For `d = 1`, `Q = A`. -/
theorem Qq_one (u : ℝ) : Qq 1 E E1 E2 u = Aq E2 u := by
  simp only [Qq, Nat.cast_one, sub_self, zero_mul, sub_zero, one_mul]

/-- For `d = 1`, `F_λ = A u (2E' - λ) + R (4A - R)`. -/
theorem Fq_one (u : ℝ) :
    Fq 1 lam E E1 E2 u
      = Aq E2 u * u * (2 * E1 u - lam) + Rq E E1 u * (4 * Aq E2 u - Rq E E1 u) := by
  simp only [Fq, Qq_one, Nat.cast_one, one_mul]

/-- In dimension one the LMS condition follows from `A > 0` and `F_λ ≥ 0` on `(0,∞)`. -/
theorem lmsCondition_one (hE1 : ∀ u : ℝ, 0 < u → HasDerivAt E (E1 u) u)
    (hE2 : ∀ u : ℝ, 0 < u → HasDerivAt E1 (E2 u) u) (hA : ∀ u : ℝ, 0 < u → 0 < Aq E2 u)
    (hF : ∀ u : ℝ, 0 < u →
      0 ≤ Aq E2 u * u * (2 * E1 u - lam) + Rq E E1 u * (4 * Aq E2 u - Rq E E1 u)) :
    LMSCondition 1 lam E := by
  refine ex_reduced_sufficient one_ne_zero hE1 hE2 ?_ ?_
  · intro u hu
    simp
  · intro u hu
    have hQ : 0 < Qq 1 E E1 E2 u := by
      rw [Qq_one]
      exact hA u hu
    have hF' : 0 ≤ Fq 1 lam E E1 E2 u := by
      rw [Fq_one]
      exact hF u hu
    exact ⟨hQ.le, hF', Tq_nonneg_of_Qq_pos one_ne_zero hQ hF'⟩

end OneDim

/-- A function with nonnegative derivative on `(0,∞)`, continuous on `[0,∞)` and
nonnegative at `0`, is nonnegative on `[0,∞)`. -/
theorem nonneg_of_nonneg_deriv {f f' : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ici 0)) (hzero : 0 ≤ f 0)
    (hderiv : ∀ x : ℝ, 0 < x → HasDerivAt f (f' x) x)
    (hpos : ∀ x : ℝ, 0 < x → 0 ≤ f' x) (c : ℝ) (hc : 0 ≤ c) : 0 ≤ f c := by
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (0 : ℝ)) hcont
    · intro x hx
      exact (hderiv x (by simpa using hx)).hasDerivWithinAt
    · intro x hx
      exact hpos x (by simpa using hx)
  exact hzero.trans (hm (by simp) hc hc)

/-! ### (b) The density `√(1+c²) - 1` -/

/-- `r = √(1+c²)`. -/
noncomputable def radius (c : ℝ) : ℝ := Real.sqrt (1 + c ^ 2)

/-- `E(c) = √(1+c²) - 1`. -/
noncomputable def sqE (c : ℝ) : ℝ := radius c - 1

/-- `E' = c/r`. -/
noncomputable def sqE1 (c : ℝ) : ℝ := c / radius c

/-- `E'' = r^{-3}`. -/
noncomputable def sqE2 (c : ℝ) : ℝ := 1 / radius c ^ 3

theorem radius_pos (c : ℝ) : 0 < radius c := Real.sqrt_pos.2 (by positivity)

theorem radius_sq (c : ℝ) : radius c ^ 2 = 1 + c ^ 2 := Real.sq_sqrt (by positivity)

theorem one_le_radius (c : ℝ) : 1 ≤ radius c := by
  have h := radius_pos c
  nlinarith [radius_sq c, sq_nonneg c]

theorem hasDerivAt_radius (c : ℝ) : HasDerivAt radius (sqE1 c) c := by
  have h := (((hasDerivAt_id c).pow 2).const_add 1).sqrt (by dsimp; positivity)
  convert! h using 1
  dsimp [sqE1, radius]
  ring

theorem hasDerivAt_sqE (c : ℝ) : HasDerivAt sqE (sqE1 c) c :=
  (hasDerivAt_radius c).sub_const 1

theorem hasDerivAt_sqE1 (c : ℝ) : HasDerivAt sqE1 (sqE2 c) c := by
  have hn := (radius_pos c).ne'
  convert! (hasDerivAt_id c).div (hasDerivAt_radius c) hn using 1
  dsimp [sqE2, sqE1]
  field_simp
  nlinarith [radius_sq c]

/-- `A = (r² - 1)/r³`. -/
theorem Aq_sqE (c : ℝ) : Aq sqE2 c = (radius c ^ 2 - 1) / radius c ^ 3 := by
  have hc2 : c ^ 2 = radius c ^ 2 - 1 := by linarith [radius_sq c]
  simp only [Aq, sqE2]
  rw [hc2]
  ring

/-- `u E' = (r² - 1)/r`. -/
theorem mul_sqE1 (c : ℝ) : c * sqE1 c = (radius c ^ 2 - 1) / radius c := by
  have hc2 : c ^ 2 = radius c ^ 2 - 1 := by linarith [radius_sq c]
  simp only [sqE1]
  rw [← hc2]
  ring

/-- `R = (r - 1)/r`. -/
theorem Rq_sqE (c : ℝ) : Rq sqE sqE1 c = (radius c - 1) / radius c := by
  have hn := (radius_pos c).ne'
  simp only [Rq, sqE]
  rw [mul_sqE1]
  field_simp
  ring

/-- `F_0 = (r-1)² (r² + 8r + 6)/r⁴`. -/
theorem Fq_sqE (c : ℝ) :
    Aq sqE2 c * c * (2 * sqE1 c - 0) + Rq sqE sqE1 c * (4 * Aq sqE2 c - Rq sqE sqE1 c)
      = (radius c - 1) ^ 2 * (radius c ^ 2 + 8 * radius c + 6) / radius c ^ 4 := by
  have hn := (radius_pos c).ne'
  have eF : Aq sqE2 c * c * (2 * sqE1 c - 0) + Rq sqE sqE1 c * (4 * Aq sqE2 c - Rq sqE sqE1 c)
      = Aq sqE2 c * (2 * (c * sqE1 c)) + Rq sqE sqE1 c * (4 * Aq sqE2 c - Rq sqE sqE1 c) := by
    ring
  rw [eF, Aq_sqE, mul_sqE1, Rq_sqE]
  field_simp
  ring

/-- **Proposition `ex:d1`(b).**  For `d = 1`, `E(c) = √(1+c²) - 1` satisfies the LMS
condition with constant `0`. -/
theorem ex_d1_sqrt : LMSCondition 1 0 sqE := by
  refine lmsCondition_one (E1 := sqE1) (E2 := sqE2) (fun u _ => hasDerivAt_sqE u)
    (fun u _ => hasDerivAt_sqE1 u) ?_ ?_
  · intro u hu
    simp only [Aq, sqE2]
    exact mul_pos (sq_pos_of_pos hu) (div_pos zero_lt_one (pow_pos (radius_pos u) _))
  · intro u hu
    rw [Fq_sqE]
    have hr := radius_pos u
    positivity

theorem isEnergyDensity_sqE : IsEnergyDensity sqE := by
  have hmono : MonotoneOn sqE1 (interior (Ici (0 : ℝ))) := by
    have h : Monotone sqE1 :=
      monotone_of_deriv_nonneg (fun x => (hasDerivAt_sqE1 x).differentiableAt) (fun x => by
        rw [(hasDerivAt_sqE1 x).deriv]
        exact div_nonneg zero_le_one (pow_pos (radius_pos x) _).le)
    exact h.monotoneOn _
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun c _ => (hasDerivAt_sqE c).continuousAt.continuousWithinAt)
    (fun c _ => (hasDerivAt_sqE c).differentiableAt.differentiableWithinAt)
    (hmono.congr (fun t _ => ((hasDerivAt_sqE t).deriv).symm)), by simp [sqE, radius],
    (hasDerivAt_sqE 0).continuousAt.continuousWithinAt⟩

/-- `e₀ = 0` for `√(1+c²) - 1`. -/
theorem slopeZero_sqE : slopeZero sqE = ((0 : ℝ) : EReal) := by
  have h := hasDerivAt_sqE 0
  have e : sqE1 0 = 0 := by simp [sqE1]
  rw [e] at h
  exact slopeZero_eq_of_hasDerivAt isEnergyDensity_sqE h

/-- `E'_∞ = 1` for `√(1+c²) - 1`. -/
theorem slopeInf_sqE : slopeInf sqE = ((1 : ℝ) : EReal) := by
  refine slopeInf_eq_of_tendsto isEnergyDensity_sqE ?_
  have h0 : Tendsto (fun c : ℝ => 1 - c⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hr : c ≤ radius c := by
      nlinarith [radius_sq c, radius_pos c]
    rw [le_div_iff₀ hc]
    have e : (1 - c⁻¹) * c = c - 1 := by
      field_simp
    rw [e]
    simp only [sqE]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have hr : radius c ≤ c + 1 := by
      nlinarith [radius_sq c, radius_pos c]
    rw [div_le_one hc]
    simp only [sqE]
    linarith

/-! ### (a) The density `-arctan c` -/

/-- `E(c) = -arctan c`. -/
noncomputable def arcE (c : ℝ) : ℝ := -Real.arctan c

/-- `E' = -1/(1+c²)`. -/
noncomputable def arcE1 (c : ℝ) : ℝ := -1 / (1 + c ^ 2)

/-- `E'' = 2c/(1+c²)²`. -/
noncomputable def arcE2 (c : ℝ) : ℝ := 2 * c / (1 + c ^ 2) ^ 2

/-- `R = L(u) = arctan u - u/(1+u²)`. -/
noncomputable def arcL (c : ℝ) : ℝ := Real.arctan c - c / (1 + c ^ 2)

theorem hasDerivAt_arcE (c : ℝ) : HasDerivAt arcE (arcE1 c) c := by
  convert! (Real.hasDerivAt_arctan c).neg using 1
  simp [arcE1, div_eq_mul_inv]

theorem hasDerivAt_arcE1 (c : ℝ) : HasDerivAt arcE1 (arcE2 c) c := by
  have hn : 1 + c ^ 2 ≠ 0 := by positivity
  convert! (hasDerivAt_const c (-1 : ℝ)).div
    (((hasDerivAt_id c).pow 2).const_add 1) hn using 1
  dsimp [arcE2]
  ring

theorem Rq_arcE (c : ℝ) : Rq arcE arcE1 c = arcL c := by
  simp only [Rq, arcE, arcE1, arcL]
  ring

theorem hasDerivAt_arcL (c : ℝ) : HasDerivAt arcL (2 * c ^ 2 / (1 + c ^ 2) ^ 2) c := by
  have hn : 1 + c ^ 2 ≠ 0 := by positivity
  convert! (Real.hasDerivAt_arctan c).sub
    ((hasDerivAt_id c).div (((hasDerivAt_id c).pow 2).const_add 1) hn) using 1
  dsimp
  field_simp
  ring

/-- `L ≥ 0`. -/
theorem arcL_nonneg (c : ℝ) (hc : 0 ≤ c) : 0 ≤ arcL c := by
  exact nonneg_of_nonneg_deriv
    (fun x _ => (hasDerivAt_arcL x).continuousAt.continuousWithinAt)
    (by norm_num [arcL])
    (fun x _ => hasDerivAt_arcL x) (fun x _ => by positivity) c hc

/-- `L ≤ (2/3) u³`. -/
theorem arcL_upper (c : ℝ) (hc : 0 ≤ c) : arcL c ≤ (2 / 3 : ℝ) * c ^ 3 := by
  let f : ℝ → ℝ := fun x => (2 / 3 : ℝ) * x ^ 3 - arcL x
  have hf (x : ℝ) :
      HasDerivAt f (2 * x ^ 2 - 2 * x ^ 2 / (1 + x ^ 2) ^ 2) x := by
    convert! (((hasDerivAt_id x).pow 3).const_mul (2 / 3 : ℝ)).sub
      (hasDerivAt_arcL x) using 1
    dsimp
    ring
  have hpos (x : ℝ) : 0 ≤ 2 * x ^ 2 - 2 * x ^ 2 / (1 + x ^ 2) ^ 2 := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have h := nonneg_of_nonneg_deriv
    (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (by norm_num [f, arcL]) (fun x _ => hf x) (fun x _ => hpos x) c hc
  exact sub_nonneg.mp h

/-- `L < π/2`. -/
theorem arcL_lt_pi_div_two (c : ℝ) (hc : 0 ≤ c) : arcL c < Real.pi / 2 := by
  have hf : 0 ≤ c / (1 + c ^ 2) := by positivity
  have ha := Real.arctan_lt_pi_div_two c
  unfold arcL
  linarith

/-- `F_{-2} = 4u⁶/(1+u²)³ + L (8u³/(1+u²)² - L)`. -/
theorem Fq_arcE (c : ℝ) :
    Aq arcE2 c * c * (2 * arcE1 c - -2) + Rq arcE arcE1 c * (4 * Aq arcE2 c - Rq arcE arcE1 c)
      = 4 * c ^ 6 / (1 + c ^ 2) ^ 3 + arcL c * (8 * c ^ 3 / (1 + c ^ 2) ^ 2 - arcL c) := by
  have hn : 1 + c ^ 2 ≠ 0 := by positivity
  rw [Rq_arcE]
  simp only [Aq, arcE2, arcE1]
  field_simp
  ring

/-- `F_{-2} ≥ 0` on `[0,∞)` (the three ranges `u ≤ 1`, `1 ≤ u ≤ 3`, `u ≥ 3` of the paper). -/
theorem Fq_arcE_nonneg (c : ℝ) (hc : 0 ≤ c) :
    0 ≤ 4 * c ^ 6 / (1 + c ^ 2) ^ 3 + arcL c * (8 * c ^ 3 / (1 + c ^ 2) ^ 2 - arcL c) := by
  have hL0 := arcL_nonneg c hc
  have hLpi := arcL_lt_pi_div_two c hc
  by_cases hc1 : c ≤ 1
  · have hden : (1 + c ^ 2) ^ 2 ≤ 4 := by
      have h := mul_nonneg hc (by linarith : 0 ≤ 1 - c)
      nlinarith [sq_nonneg (c ^ 2 - 1)]
    have hterm : 2 * c ^ 3 ≤ 8 * c ^ 3 / (1 + c ^ 2) ^ 2 := by
      apply (le_div_iff₀ (by positivity)).2
      have h := mul_nonneg (by positivity : 0 ≤ c ^ 3) (sub_nonneg.mpr hden)
      nlinarith
    have hLup : arcL c ≤ 8 * c ^ 3 / (1 + c ^ 2) ^ 2 := by
      have h := arcL_upper c hc
      have hp : 0 ≤ c ^ 3 := by positivity
      linarith
    exact add_nonneg (by positivity) (mul_nonneg hL0 (sub_nonneg.mpr hLup))
  · by_cases hc3 : c ≤ 3
    · have hden : (1 + c ^ 2) ^ 2 ≤ 4 * c ^ 3 := by
        have h := mul_nonneg (by linarith : 0 ≤ c - 1)
          (show 0 ≤ (3 - c) * c ^ 2 + c + 1 by
            have := mul_nonneg (by linarith : 0 ≤ 3 - c) (sq_nonneg c)
            linarith)
        nlinarith
      have hterm : 2 ≤ 8 * c ^ 3 / (1 + c ^ 2) ^ 2 := by
        apply (le_div_iff₀ (by positivity)).2
        linarith
      have hLup : arcL c ≤ 8 * c ^ 3 / (1 + c ^ 2) ^ 2 := by
        linarith [Real.pi_lt_four]
      exact add_nonneg (by positivity) (mul_nonneg hL0 (sub_nonneg.mpr hLup))
    · have hratio : (9 / 10 : ℝ) ≤ c ^ 2 / (1 + c ^ 2) := by
        apply (le_div_iff₀ (by positivity)).2
        nlinarith
      have hcube : (9 / 10 : ℝ) ^ 3 ≤ (c ^ 2 / (1 + c ^ 2)) ^ 3 := by
        gcongr
      have he : 4 * c ^ 6 / (1 + c ^ 2) ^ 3 =
          4 * (c ^ 2 / (1 + c ^ 2)) ^ 3 := by rw [div_pow]; ring
      have hterm : (729 / 250 : ℝ) ≤ 4 * c ^ 6 / (1 + c ^ 2) ^ 3 := by
        rw [he]
        norm_num at hcube ⊢
        linarith
      have hLbound : arcL c ≤ (63 / 40 : ℝ) := by
        linarith [Real.pi_lt_d2]
      have hLsq : arcL c ^ 2 ≤ (3969 / 1600 : ℝ) := by
        have h := mul_nonneg (sub_nonneg.mpr hLbound)
          (show 0 ≤ 63 / 40 + arcL c by positivity)
        nlinarith
      have hprod : 0 ≤ arcL c * (8 * c ^ 3 / (1 + c ^ 2) ^ 2) :=
        mul_nonneg hL0 (by positivity)
      nlinarith

/-- **Proposition `ex:d1`(a).**  For `d = 1`, `E(c) = -arctan c` satisfies the LMS condition
with constant `-2`. -/
theorem ex_d1_arctan : LMSCondition 1 (-2) arcE := by
  refine lmsCondition_one (E1 := arcE1) (E2 := arcE2) (fun u _ => hasDerivAt_arcE u)
    (fun u _ => hasDerivAt_arcE1 u) ?_ ?_
  · intro u hu
    simp only [Aq, arcE2]
    positivity
  · intro u hu
    rw [Fq_arcE]
    exact Fq_arcE_nonneg u hu.le

theorem isEnergyDensity_arcE : IsEnergyDensity arcE := by
  have hint : interior (Ici (0 : ℝ)) = Ioi 0 := interior_Ici
  have hmono : MonotoneOn arcE1 (Ioi 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun t _ => (hasDerivAt_arcE1 t).continuousAt.continuousWithinAt)
      (fun t _ => (hasDerivAt_arcE1 t).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    have ht0 : (0 : ℝ) < t := interior_subset ht
    rw [(hasDerivAt_arcE1 t).deriv]
    simp only [arcE2]
    positivity
  refine ⟨MonotoneOn.convexOn_of_deriv (convex_Ici 0)
    (fun c _ => (hasDerivAt_arcE c).continuousAt.continuousWithinAt)
    (fun c _ => (hasDerivAt_arcE c).differentiableAt.differentiableWithinAt) ?_,
    by simp [arcE], (hasDerivAt_arcE 0).continuousAt.continuousWithinAt⟩
  rw [hint]
  exact hmono.congr (fun t _ => ((hasDerivAt_arcE t).deriv).symm)

/-- `e₀ = -1` for `-arctan c`. -/
theorem slopeZero_arcE : slopeZero arcE = ((-1 : ℝ) : EReal) := by
  have h := hasDerivAt_arcE 0
  have e : arcE1 0 = -1 := by simp [arcE1]
  rw [e] at h
  exact slopeZero_eq_of_hasDerivAt isEnergyDensity_arcE h

/-- `E'_∞ = 0` for `-arctan c`. -/
theorem slopeInf_arcE : slopeInf arcE = ((0 : ℝ) : EReal) := by
  refine slopeInf_eq_of_tendsto isEnergyDensity_arcE ?_
  have h0 : Tendsto (fun c : ℝ => -(Real.pi / 2) * c⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (-(Real.pi / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have ha := Real.arctan_lt_pi_div_two c
    rw [le_div_iff₀ hc]
    have e : -(Real.pi / 2) * c⁻¹ * c = -(Real.pi / 2) := by
      field_simp
    rw [e]
    simp only [arcE]
    linarith
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
    have ha : Real.arctan 0 ≤ Real.arctan c := Real.arctan_strictMono.monotone hc.le
    rw [Real.arctan_zero] at ha
    rw [div_le_iff₀ hc, zero_mul]
    simp only [arcE]
    linarith

/-! ### Composites with `tr:consequences` -/

section Consequences

variable {M P : Type*} [MetricSpace M] [MetricSpace P] {H : HKSpace M} {S : H.Sphere P}
  [Nonempty P] {𝓔 : M → EReal}

/-- **Proposition `ex:d1`(a) on both spaces**, at interface level: constant `-2` on `HK`
and `-2 = 2(e₀ - E'_∞)` on `SHK`. -/
theorem ex_d1_arctan_consequences (h : IsInternalEnergy S 1 arcE 𝓔) :
    StronglyGeodesicallyConvex 𝓔 (-2) ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2) := by
  have h1 := tr_consequences h ex_d1_arctan
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 0 (by rw [slopeInf_arcE])
  have e : (-2 : ℝ) - 2 * 0 = -2 := by ring
  rwa [e] at h2

/-- **Proposition `ex:d1`(b) on both spaces**, at interface level: constant `0` on `HK` and
`-2 = 2(e₀ - E'_∞)` on `SHK`. -/
theorem ex_d1_sqrt_consequences (h : IsInternalEnergy S 1 sqE 𝓔) :
    StronglyGeodesicallyConvex 𝓔 0 ∧
      StronglyGeodesicallyConvex (fun ν : P => 𝓔 (S.toM ν)) (-2) := by
  have h1 := tr_consequences h ex_d1_sqrt
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2 1 (by rw [slopeInf_sqE])
  have e : (0 : ℝ) - 2 * 1 = -2 := by ring
  rwa [e] at h2

end Consequences

end EVIPaper.Sec4
