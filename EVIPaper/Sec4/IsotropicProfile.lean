module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.Reduced
import Mathlib.Tactic

/-!
# The isotropic center test in Appendix C

Lemma C.3 computes the two derivatives of the midpoint excess at the unperturbed density.
The density is differentiable on the test band, and its derivative is differentiable at the center.

Scalar differentiation by antigravity (§146). Integration and open-band proof by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4

open Filter Set Real
open scoped Topology

/-- Midpoint excess at the center of the isotropic quadratic perturbation
with constant term `α * τ` and scalar linear map `(τ * β) • id`. -/
noncomputable def isotropicExcess (d : ℕ) (lam c : ℝ) (E : ℝ → ℝ) (α β τ : ℝ) : ℝ :=
  let a := exp (-2 * α * τ)
  let R := (a + 1) / 2
  let H := 1 - τ * β * (a / (a + 1))
  (1 / 2 : ℝ) * (E (c * exp (-4 * α * τ) / (1 - τ * β) ^ d) * (1 - τ * β) ^ d)
    + (1 / 2 : ℝ) * E c
    - E (c * R ^ 2 / H ^ d) * H ^ d
    - lam / 8 * c * (a - 1) ^ 2

@[simp] theorem isotropicExcess_zero (d : ℕ) (lam c : ℝ) (E : ℝ → ℝ) (α β : ℝ) :
    isotropicExcess d lam c E α β 0 = 0 := by
  simp [isotropicExcess]
  ring

/-- Lemma C.3. The center excess has zero first derivative and second derivative
`Bλ(c)[−dβ, 4α] / 4` at zero. The density derivative only has to be differentiable at `c`. -/
theorem nc_clause1_derivatives {d : ℕ} (hd : 1 ≤ d) {lam c α β : ℝ}
    {band : Set ℝ} (hopen : IsOpen band) (hc : c ∈ band) {E E₁ E₂ : ℝ → ℝ}
    (hE1 : ∀ u ∈ band, HasDerivAt E (E₁ u) u)
    (hE2 : HasDerivAt E₁ (E₂ c) c) :
    HasDerivAt (isotropicExcess d lam c E α β) 0 0 ∧
      HasDerivAt (deriv (isotropicExcess d lam c E α β))
        (Bform d lam E E₁ E₂ c (-(d : ℝ) * β) (4 * α) / 4) 0 := by
  let a (τ : ℝ) : ℝ := exp (-2 * α * τ)
  let R (τ : ℝ) : ℝ := (a τ + 1) / 2
  let P (τ : ℝ) : ℝ := a τ / (a τ + 1)
  let H (τ : ℝ) : ℝ := 1 - τ * β * P τ
  let h0 (τ : ℝ) : ℝ := 1 - τ * β
  let u0 (τ : ℝ) : ℝ := c * exp (-4 * α * τ) / h0 τ ^ d
  let um (τ : ℝ) : ℝ := c * R τ ^ 2 / H τ ^ d
  have hu0_cont : ContinuousAt u0 0 := by
    dsimp [u0, h0]
    fun_prop (disch := norm_num)
  have hum_cont : ContinuousAt um 0 := by
    dsimp [um, R, H, P, a]
    fun_prop (disch := norm_num)
  have hu0_0 : u0 0 = c := by simp [u0, h0]
  have hum_0 : um 0 = c := by simp [um, R, H, P, a]
  have hH_cont : ContinuousAt H 0 := by
    dsimp [H, P, a]
    fun_prop (disch := norm_num)
  have hh0_cont : ContinuousAt h0 0 := by dsimp [h0]; fun_prop
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), (u0 τ ∈ band ∧ um τ ∈ band) ∧ 0 < h0 τ ∧ 0 < H τ :=
    ((hu0_cont.eventually (hu0_0 ▸ hopen.mem_nhds hc)).and
      (hum_cont.eventually (hum_0 ▸ hopen.mem_nhds hc))).and
      ((hh0_cont.eventually (Ioi_mem_nhds (by simp [h0]))).and
        (hH_cont.eventually (Ioi_mem_nhds (by simp [H]))))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hgood (τ : ℝ) (hτ : τ ∈ Ioo (-δ) δ) :
      (u0 τ ∈ band ∧ um τ ∈ band) ∧ 0 < h0 τ ∧ 0 < H τ :=
    hball (by simpa [Real.dist_eq] using abs_lt.mpr hτ)
  have hmem_dom (τ : ℝ) (hτ : τ ∈ Ioo (-δ) δ) := (hgood τ hτ).1
  have hh0_pos (τ : ℝ) (hτ : τ ∈ Ioo (-δ) δ) := (hgood τ hτ).2.1
  have hH_pos (τ : ℝ) (hτ : τ ∈ Ioo (-δ) δ) := (hgood τ hτ).2.2
  -- Derivatives of `a, R, P, H, h0, u0, um`.
  let R' (τ : ℝ) : ℝ := -α * a τ
  let P' (τ : ℝ) : ℝ := -2 * α * a τ / (a τ + 1) ^ 2
  let H' (τ : ℝ) : ℝ := -β * P τ - τ * β * P' τ
  let u0' (τ : ℝ) : ℝ := u0 τ * (-4 * α + (d : ℝ) * β / h0 τ)
  let um' (τ : ℝ) : ℝ := um τ * (2 * R' τ / R τ - (d : ℝ) * H' τ / H τ)
  let g0' (τ : ℝ) : ℝ := E₁ (u0 τ) * u0' τ * h0 τ ^ d + E (u0 τ) * (-(d : ℝ) * β * h0 τ ^ (d - 1))
  let gm' (τ : ℝ) : ℝ := E₁ (um τ) * um' τ * H τ ^ d + E (um τ) * ((d : ℝ) * H τ ^ (d - 1) * H' τ)
  let F' (τ : ℝ) : ℝ := (1 / 2 : ℝ) * g0' τ - gm' τ + lam / 2 * c * α * a τ * (a τ - 1)
  have ha_d (τ : ℝ) : HasDerivAt a (-2 * α * a τ) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -2 * α * t) (-2 * α) τ := by
      simpa using (hasDerivAt_id τ).const_mul (-2 * α)
    simpa [a, mul_comm] using h1.exp
  have hR_d (τ : ℝ) : HasDerivAt R (R' τ) τ := by
    exact (((ha_d τ).add_const 1).div_const 2).congr_deriv (by dsimp [R']; ring)
  have hP_d (τ : ℝ) : HasDerivAt P (P' τ) τ := by
    have ha1 : a τ + 1 ≠ 0 := by dsimp [a]; positivity
    exact ((ha_d τ).div ((ha_d τ).add_const 1) ha1).congr_deriv
      (by dsimp [P']; field_simp [ha1]; ring)
  have hH_d (τ : ℝ) : HasDerivAt H (H' τ) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * β) β τ := by
      simpa using (hasDerivAt_id τ).mul_const β
    exact ((h1.mul (hP_d τ)).const_sub 1).congr_deriv (by dsimp [H']; ring)
  have hh0_d (τ : ℝ) : HasDerivAt h0 (-β) τ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * β) β τ := by
      simpa using (hasDerivAt_id τ).mul_const β
    exact h1.const_sub 1
  have hu0_d : ∀ τ ∈ Ioo (-δ) δ, HasDerivAt u0 (u0' τ) τ := by
    intro τ hτ
    have hh := (hh0_pos τ hτ).ne'
    have he1 : HasDerivAt (fun t : ℝ ↦ c * exp (-4 * α * t))
        (-4 * α * (c * exp (-4 * α * τ))) τ := by
      have hl : HasDerivAt (fun t : ℝ ↦ -4 * α * t) (-4 * α) τ := by
        simpa using (hasDerivAt_id τ).const_mul (-4 * α)
      exact (hl.exp.const_mul c).congr_deriv (by ring)
    have hpow : HasDerivAt (fun t : ℝ ↦ h0 t ^ d) ((d : ℝ) * h0 τ ^ (d - 1) * (-β)) τ := by
      have h := (hasDerivAt_pow d (h0 τ)).comp τ (hh0_d τ)
      exact h
    have hq := he1.div hpow (pow_ne_zero d hh)
    refine hq.congr_deriv ?_
    dsimp [u0', u0]
    have hpd : h0 τ ^ d = h0 τ ^ (d - 1) * h0 τ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpd]
    field_simp [hh, pow_ne_zero (d - 1) hh]
    ring
  have hum_d : ∀ τ ∈ Ioo (-δ) δ, HasDerivAt um (um' τ) τ := by
    intro τ hτ
    have hH := (hH_pos τ hτ).ne'
    have hR : R τ ≠ 0 := by dsimp [R, a]; positivity
    have hnum : HasDerivAt (fun t : ℝ ↦ c * R t ^ 2) (c * (2 * R τ * R' τ)) τ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ R t ^ 2) (2 * R τ ^ (2 - 1) * R' τ) τ := by
        have h := (hasDerivAt_pow 2 (R τ)).comp τ (hR_d τ)
        exact h
      exact (hsq.const_mul c).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ H t ^ d) ((d : ℝ) * H τ ^ (d - 1) * H' τ) τ := by
      have h := (hasDerivAt_pow d (H τ)).comp τ (hH_d τ)
      exact h
    have hq := hnum.div hden (pow_ne_zero d hH)
    refine hq.congr_deriv ?_
    dsimp [um', um]
    have hpd : H τ ^ d = H τ ^ (d - 1) * H τ := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [hpd]
    field_simp [hR, hH, pow_ne_zero (d - 1) hH]
  have hF_d : ∀ τ ∈ Ioo (-δ) δ, HasDerivAt (isotropicExcess d lam c E α β) (F' τ) τ := by
    intro τ hτ
    obtain ⟨hdu0, hdum⟩ := hmem_dom τ hτ
    have hg0 : HasDerivAt (fun t : ℝ ↦ E (u0 t) * h0 t ^ d) (g0' τ) τ := by
      have hE : HasDerivAt (fun t : ℝ ↦ E (u0 t)) (E₁ (u0 τ) * u0' τ) τ := by
        have h := (hE1 (u0 τ) hdu0).comp τ (hu0_d τ hτ)
        exact h
      have hpow : HasDerivAt (fun t : ℝ ↦ h0 t ^ d) ((d : ℝ) * h0 τ ^ (d - 1) * (-β)) τ := by
        have h := (hasDerivAt_pow d (h0 τ)).comp τ (hh0_d τ)
        exact h
      exact (hE.mul hpow).congr_deriv (by dsimp [g0']; ring)
    have hgm : HasDerivAt (fun t : ℝ ↦ E (um t) * H t ^ d) (gm' τ) τ := by
      have hE : HasDerivAt (fun t : ℝ ↦ E (um t)) (E₁ (um τ) * um' τ) τ := by
        have h := (hE1 (um τ) hdum).comp τ (hum_d τ hτ)
        exact h
      have hpow : HasDerivAt (fun t : ℝ ↦ H t ^ d) ((d : ℝ) * H τ ^ (d - 1) * H' τ) τ := by
        have h := (hasDerivAt_pow d (H τ)).comp τ (hH_d τ)
        exact h
      exact (hE.mul hpow).congr_deriv (by dsimp [gm'])
    have hlam : HasDerivAt (fun t : ℝ ↦ lam / 8 * c * (a t - 1) ^ 2)
        (-(lam / 2 * c * α * a τ * (a τ - 1))) τ := by
      have hsq : HasDerivAt (fun t : ℝ ↦ (a t - 1) ^ 2)
          (2 * (a τ - 1) ^ (2 - 1) * (-2 * α * a τ)) τ := by
        have h := (hasDerivAt_pow 2 (a τ - 1)).comp τ ((ha_d τ).sub_const 1)
        exact h
      exact (hsq.const_mul (lam / 8 * c)).congr_deriv (by ring)
    have hcomb := (((hg0.const_mul (1 / 2 : ℝ)).add_const ((1 / 2 : ℝ) * E c)).sub hgm).sub hlam
    exact hcomb.congr_deriv (by dsimp [F']; ring)
  -- Values at `τ = 0`
  have ha0 : a 0 = 1 := by simp [a]
  have hR0 : R 0 = 1 := by simp [R, a]
  have hR'0 : R' 0 = -α := by simp [R', a]
  have hP0 : P 0 = 1 / 2 := by simp [P, a]; norm_num
  have hP'0 : P' 0 = -α / 2 := by simp [P', a]; ring
  have hH0 : H 0 = 1 := by simp [H]
  have hH'0 : H' 0 = -β / 2 := by simp [H', hP0]; ring
  have hh00 : h0 0 = 1 := by simp [h0]
  have hu0'0 : u0' 0 = c * (-4 * α + (d : ℝ) * β) := by simp [u0', hu0_0, hh00]
  have hum'0 : um' 0 = c * (-2 * α + (d : ℝ) * β / 2) := by
    dsimp [um']; rw [hum_0, hR0, hR'0, hH0, hH'0]; ring
  have hF'_zero : F' 0 = 0 := by
    dsimp [F', g0', gm']
    rw [hu0_0, hum_0, hu0'0, hum'0, hh00, hH0, hH'0, ha0, one_pow, one_pow]
    ring
  -- Differentiate the two energy terms and the HK distance penalty at the center.
  have hF'_deriv_zero : HasDerivAt F' (Bform d lam E E₁ E₂ c (-(d : ℝ) * β) (4 * α) / 4) 0 := by
    have h0mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ_pos⟩
    have hR'_d : HasDerivAt R' (2 * α ^ 2) 0 := by
      exact ((ha_d 0).const_mul (-α)).congr_deriv (by rw [ha0]; ring)
    have hH'_d : HasDerivAt H' (α * β) 0 := by
      have h1 := (hP_d 0).const_mul (-β)
      have h2 : HasDerivAt (fun t : ℝ ↦ t * β * P' t) (β * P' 0) 0 := by
        have hl : HasDerivAt (fun t : ℝ ↦ t * β) β 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const β
        have hd' : DifferentiableAt ℝ P' 0 := by
          dsimp [P', a]; fun_prop (disch := positivity)
        exact (hl.mul hd'.hasDerivAt).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by rw [hP'0]; ring)
    have hu0'_d : HasDerivAt u0'
        (u0' 0 * (-4 * α + (d : ℝ) * β) + c * ((d : ℝ) * β ^ 2)) 0 := by
      have hf2 : HasDerivAt (fun t : ℝ ↦ -4 * α + (d : ℝ) * β / h0 t) ((d : ℝ) * β ^ 2) 0 := by
        have hd1 := (hasDerivAt_const (0 : ℝ) ((d : ℝ) * β)).div (hh0_d 0) (by rw [hh00]; norm_num)
        exact (hd1.const_add (-4 * α)).congr_deriv (by rw [hh00]; ring)
      exact ((hu0_d 0 h0mem).mul hf2).congr_deriv (by rw [hu0_0, hh00]; ring)
    have hum'_d : HasDerivAt um'
        (um' 0 * (-2 * α + (d : ℝ) * β / 2) +
          c * (2 * α ^ 2 - (d : ℝ) * (α * β - β ^ 2 / 4))) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * R' t / R t) (2 * α ^ 2) 0 := by
        have h := (hR'_d.const_mul 2).div (hR_d 0) (by rw [hR0]; norm_num)
        exact h.congr_deriv (by rw [hR0, hR'0]; ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ (d : ℝ) * H' t / H t)
          ((d : ℝ) * (α * β - β ^ 2 / 4)) 0 := by
        have h := (hH'_d.const_mul (d : ℝ)).div (hH_d 0) (by rw [hH0]; norm_num)
        exact h.congr_deriv (by rw [hH0, hH'0]; ring)
      exact ((hum_d 0 h0mem).mul (hd1.sub hd2)).congr_deriv
        (by simp only [Pi.sub_apply]; rw [hum_0, hR0, hR'0, hH0, hH'0]; ring)
    have hE1_u0 : HasDerivAt (fun t : ℝ ↦ E₁ (u0 t)) (E₂ c * u0' 0) 0 := by
      have h := (hu0_0 ▸ hE2 : HasDerivAt E₁ (E₂ c) (u0 0)).comp (0 : ℝ) (hu0_d 0 h0mem)
      exact h
    have hE1_um : HasDerivAt (fun t : ℝ ↦ E₁ (um t)) (E₂ c * um' 0) 0 := by
      have h := (hum_0 ▸ hE2 : HasDerivAt E₁ (E₂ c) (um 0)).comp (0 : ℝ) (hum_d 0 h0mem)
      exact h
    have hE_u0 : HasDerivAt (fun t : ℝ ↦ E (u0 t)) (E₁ c * u0' 0) 0 := by
      have h := (hu0_0 ▸ hE1 c hc : HasDerivAt E (E₁ c) (u0 0)).comp
        (0 : ℝ) (hu0_d 0 h0mem)
      exact h
    have hE_um : HasDerivAt (fun t : ℝ ↦ E (um t)) (E₁ c * um' 0) 0 := by
      have h := (hum_0 ▸ hE1 c hc : HasDerivAt E (E₁ c) (um 0)).comp
        (0 : ℝ) (hum_d 0 h0mem)
      exact h
    have hh0_pow_d : HasDerivAt (fun t : ℝ ↦ h0 t ^ d) (-(d : ℝ) * β) 0 := by
      have h := (hasDerivAt_pow d (h0 0)).comp (0 : ℝ) (hh0_d 0)
      exact h.congr_deriv (by rw [hh00]; norm_num)
    have hh0_pow_dm1 : HasDerivAt (fun t : ℝ ↦ h0 t ^ (d - 1)) (-(((d : ℝ) - 1) * β)) 0 := by
      have h := (hasDerivAt_pow (d - 1) (h0 0)).comp (0 : ℝ) (hh0_d 0)
      refine h.congr_deriv ?_
      rw [hh00, one_pow, Nat.cast_sub hd, Nat.cast_one]; ring
    have hH_pow_d : HasDerivAt (fun t : ℝ ↦ H t ^ d) (-(d : ℝ) * β / 2) 0 := by
      have h := (hasDerivAt_pow d (H 0)).comp (0 : ℝ) (hH_d 0)
      exact h.congr_deriv (by rw [hH0, hH'0]; norm_num; ring)
    have hH_pow_dm1 : HasDerivAt (fun t : ℝ ↦ H t ^ (d - 1)) (-(((d : ℝ) - 1) * β / 2)) 0 := by
      have h := (hasDerivAt_pow (d - 1) (H 0)).comp (0 : ℝ) (hH_d 0)
      refine h.congr_deriv ?_
      rw [hH0, hH'0, one_pow, Nat.cast_sub hd, Nat.cast_one]; ring
    have hg0'_d : HasDerivAt g0'
        ((E₂ c * u0' 0 * u0' 0 + E₁ c * (u0' 0 * (-4 * α + (d : ℝ) * β) + c * ((d : ℝ) * β ^ 2)))
          + E₁ c * u0' 0 * (-(d : ℝ) * β)
          + (E₁ c * u0' 0 * (-(d : ℝ) * β) + E c * ((d : ℝ) * ((d : ℝ) - 1) * β ^ 2))) 0 := by
      have ht1 := (hE1_u0.mul hu0'_d).mul hh0_pow_d
      have ht2 := hE_u0.mul (hh0_pow_dm1.const_mul (-(d : ℝ) * β))
      refine (ht1.add ht2).congr_deriv ?_
      simp only [Pi.mul_apply]
      rw [hu0_0, hh00, one_pow, one_pow]; ring
    have hgm'_d : HasDerivAt gm'
        ((E₂ c * um' 0 * um' 0 + E₁ c * (um' 0 * (-2 * α + (d : ℝ) * β / 2) +
            c * (2 * α ^ 2 - (d : ℝ) * (α * β - β ^ 2 / 4))))
          + E₁ c * um' 0 * (-(d : ℝ) * β / 2)
          + (E₁ c * um' 0 * (-(d : ℝ) * β / 2) +
            E c * ((d : ℝ) * ((d : ℝ) - 1) * β ^ 2 / 4 + (d : ℝ) * α * β))) 0 := by
      have ht1 := (hE1_um.mul hum'_d).mul hH_pow_d
      have hmul := (hH_pow_dm1.const_mul (d : ℝ)).mul hH'_d
      have ht2 := hE_um.mul hmul
      refine (ht1.add ht2).congr_deriv ?_
      simp only [Pi.mul_apply]
      rw [hum_0, hH0, hH'0, one_pow, one_pow]; ring
    have hlam_d : HasDerivAt (fun t : ℝ ↦ lam / 2 * c * α * a t * (a t - 1))
        (-(lam * c * α ^ 2)) 0 := by
      have h1 := ((ha_d 0).const_mul (lam / 2 * c * α)).mul ((ha_d 0).sub_const 1)
      exact h1.congr_deriv (by rw [ha0]; ring)
    have hcomb := ((hg0'_d.const_mul (1 / 2 : ℝ)).sub hgm'_d).add hlam_d
    refine hcomb.congr_deriv ?_
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hu0'0, hum'0]
    simp only [Bform, Tq, Aq, Rq]
    field_simp [hd_ne]
    ring
  have hz : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ_pos, hδ_pos⟩
  refine ⟨(hF_d 0 hz).congr_deriv hF'_zero, hF'_deriv_zero.congr_of_eventuallyEq ?_⟩
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with τ hτ using (hF_d τ hτ).deriv

/-- The negative-curvature conclusion of Lemma C.3. Both perturbed densities stay in
the open band, with the time arbitrarily small on the positive side. -/
theorem nc_clause1_exists_neg {d : ℕ} (hd : 1 ≤ d) {lam c α β τmax : ℝ}
    {band : Set ℝ} (hopen : IsOpen band) (hc : c ∈ band) (hmax : 0 < τmax)
    {E E₁ E₂ : ℝ → ℝ} (hE1 : ∀ u ∈ band, HasDerivAt E (E₁ u) u)
    (hE2 : HasDerivAt E₁ (E₂ c) c)
    (hneg : Bform d lam E E₁ E₂ c (-(d : ℝ) * β) (4 * α) < 0) :
    ∃ τ ∈ Ioo 0 τmax,
      c * exp (-4 * α * τ) / (1 - τ * β) ^ d ∈ band ∧
      c * ((exp (-2 * α * τ) + 1) / 2) ^ 2 /
        (1 - τ * β * (exp (-2 * α * τ) / (exp (-2 * α * τ) + 1))) ^ d ∈ band ∧
      isotropicExcess d lam c E α β τ < 0 := by
  let f := isotropicExcess d lam c E α β
  let u (τ : ℝ) := c * exp (-4 * α * τ) / (1 - τ * β) ^ d
  let v (τ : ℝ) := c * ((exp (-2 * α * τ) + 1) / 2) ^ 2 /
    (1 - τ * β * (exp (-2 * α * τ) / (exp (-2 * α * τ) + 1))) ^ d
  have hu : ContinuousAt u 0 := by dsimp [u]; fun_prop (disch := norm_num)
  have hv : ContinuousAt v 0 := by dsimp [v]; fun_prop (disch := norm_num)
  have huv : ∀ᶠ τ in 𝓝 (0 : ℝ), u τ ∈ band ∧ v τ ∈ band :=
    (hu.eventually (by simpa [u] using hopen.mem_nhds hc)).and
      (hv.eventually (by simpa [v] using hopen.mem_nhds hc))
  obtain ⟨hfirst, hsecond⟩ := nc_clause1_derivatives (α := α) (β := β) (lam := lam)
    hd hopen hc hE1 hE2
  have hderiv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), deriv f τ < 0 := by
    have hs := hsecond.tendsto_slope_zero_right.eventually
      (Iio_mem_nhds (show Bform d lam E E₁ E₂ c (-(d : ℝ) * β) (4 * α) / 4 < 0 by linarith))
    filter_upwards [hs, self_mem_nhdsWithin] with τ hτ (ht : 0 < τ)
    apply neg_of_div_neg_left (b := τ) _ ht.le
    simpa only [Set.mem_Iio, zero_add, hfirst.deriv, sub_zero, smul_eq_mul, inv_mul_eq_div] using hτ
  have hall := hderiv.and ((huv.and (eventually_lt_nhds hmax)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨δ, hδ, hδprop⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hall
  let τ := δ / 2
  have hτ : τ ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  obtain ⟨_, ⟨huτ, hvτ⟩, hτmax⟩ := hδprop hτ
  have hanti : StrictAntiOn f (Icc 0 τ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 τ)
    · intro t ht
      rcases ht.1.eq_or_lt with rfl | hpos
      · exact hfirst.continuousAt.continuousWithinAt
      · exact (differentiableAt_of_deriv_ne_zero
          (hδprop ⟨hpos, ht.2.trans_lt hτ.2⟩).1.ne).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hδprop ⟨ht.1, ht.2.trans hτ.2⟩).1
  refine ⟨τ, ⟨hτ.1, hτmax⟩, huτ, hvτ, ?_⟩
  simpa [f] using hanti (left_mem_Icc.mpr hτ.1.le) (right_mem_Icc.mpr hτ.1.le) hτ.1

end EVIPaper.Sec4
