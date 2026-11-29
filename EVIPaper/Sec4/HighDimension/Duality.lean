module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec2.Energy
public import EVIPaper.Sec4.Reduced
public import EVIPaper.Sec4.ReducedConverse
public import EVIPaper.Sec4.OneFunction
public import Mathlib.Tactic

/-! Dual profiles, conjugacy, scalar obstructions and the universal extreme density.
Proofs by antigravity. Canonical integration by codex. -/

@[expose] public section

namespace EVIPaper.Sec4.HighDimension

open Set Filter Topology EVIPaper.Sec2 EVIPaper.Sec4

private lemma mem_posQuad {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (x, y) ∈ positiveQuadrant :=
  ⟨hx, hy⟩

lemma convex_comb_pos {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) : 0 < a * x + b * y := by
  rcases ha.eq_or_lt with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, zero_add, one_mul]; exact hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha' hx) (mul_nonneg hb hy.le)

/-! ### Part 1: Anisotropic scaling and impossibility of `e₀ = -∞` in `d ≥ 3` (Theorem B.1) -/

theorem Nfun_aniso_scale (d : ℕ) (lam : ℝ) (E : ℝ → ℝ)
    {τ ρ γ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hγ : 0 < γ) :
    Nfun d lam E (τ ^ (d + 2) * ρ, τ ^ d * γ) = τ ^ (2 * d) * Nfun d lam E (ρ, γ) := by
  simp only [Nfun]
  have hτ' : τ ≠ 0 := hτ.ne'
  have hρ' : ρ ≠ 0 := hρ.ne'
  have hγ' : γ ≠ 0 := hγ.ne'
  have harg : (τ ^ d * γ) ^ (d + 2) / (τ ^ (d + 2) * ρ) ^ d = γ ^ (d + 2) / ρ ^ d := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm d (d + 2)]
    have hpow : τ ^ ((d + 2) * d) ≠ 0 := pow_ne_zero _ hτ'
    field_simp
  have hcoeff : (τ ^ (d + 2) * ρ / (τ ^ d * γ)) ^ d = τ ^ (2 * d) * (ρ / γ) ^ d := by
    have h1 : τ ^ (d + 2) * ρ / (τ ^ d * γ) = τ ^ 2 * (ρ / γ) := by
      rw [pow_add]; field_simp
    rw [h1, mul_pow, ← pow_mul]
  have hquad : (τ ^ d * γ) ^ 2 = τ ^ (2 * d) * γ ^ 2 := by
    rw [mul_pow, ← pow_mul, mul_comm d 2]
  rw [harg, hcoeff, hquad]
  ring

private theorem convexOn_box_le {f : ℝ × ℝ → ℝ} (hf : ConvexOn ℝ positiveQuadrant f)
    {ρ γ x y : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ)
    (hx1 : ρ / 2 ≤ x) (hx2 : x ≤ ρ) (hy1 : γ / 2 ≤ y) (hy2 : y ≤ γ) :
    f (x, y) ≤ max (max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)))
      (max (f (ρ, γ / 2)) (f (ρ, γ))) := by
  set α : ℝ := 2 * x / ρ - 1
  set β : ℝ := 2 * y / γ - 1
  have hα0 : 0 ≤ α := by simp only [α]; rw [sub_nonneg, le_div_iff₀ hρ]; linarith
  have hα1 : α ≤ 1 := by simp only [α]; rw [sub_le_iff_le_add, div_le_iff₀ hρ]; linarith
  have hβ0 : 0 ≤ β := by simp only [β]; rw [sub_nonneg, le_div_iff₀ hγ]; linarith
  have hβ1 : β ≤ 1 := by simp only [β]; rw [sub_le_iff_le_add, div_le_iff₀ hγ]; linarith
  have hx_eq : (1 - α) * (ρ / 2) + α * ρ = x := by simp only [α]; field_simp; ring
  have hy_eq : (1 - β) * (γ / 2) + β * γ = y := by simp only [β]; field_simp; ring
  have hp1 : (ρ / 2, γ / 2) ∈ positiveQuadrant := mem_posQuad (by linarith) (by linarith)
  have hp2 : (ρ / 2, γ) ∈ positiveQuadrant := mem_posQuad (by linarith) hγ
  have hp3 : (ρ, γ / 2) ∈ positiveQuadrant := mem_posQuad hρ (by linarith)
  have hp4 : (ρ, γ) ∈ positiveQuadrant := mem_posQuad hρ hγ
  have hxy_left : (1 - β) • (ρ / 2, γ / 2) + β • (ρ / 2, γ) = (ρ / 2, y) := by
    ext
    · simp; ring
    · simp [hy_eq]
  have hxy_right : (1 - β) • (ρ, γ / 2) + β • (ρ, γ) = (ρ, y) := by
    ext
    · simp; ring
    · simp [hy_eq]
  have hxy_mid : (1 - α) • (ρ / 2, y) + α • (ρ, y) = (x, y) := by
    ext
    · simp [hx_eq]
    · simp; ring
  have hL : f (ρ / 2, y) ≤ max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)) := by
    rw [← hxy_left]
    calc f ((1 - β) • (ρ / 2, γ / 2) + β • (ρ / 2, γ))
        ≤ (1 - β) * f (ρ / 2, γ / 2) + β * f (ρ / 2, γ) :=
          hf.2 hp1 hp2 (by linarith) hβ0 (by ring)
      _ ≤ (1 - β) * max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)) +
          β * max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)) := by ring
  have hR : f (ρ, y) ≤ max (f (ρ, γ / 2)) (f (ρ, γ)) := by
    rw [← hxy_right]
    calc f ((1 - β) • (ρ, γ / 2) + β • (ρ, γ))
        ≤ (1 - β) * f (ρ, γ / 2) + β * f (ρ, γ) :=
          hf.2 hp3 hp4 (by linarith) hβ0 (by ring)
      _ ≤ (1 - β) * max (f (ρ, γ / 2)) (f (ρ, γ)) +
          β * max (f (ρ, γ / 2)) (f (ρ, γ)) := by
          gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
      _ = max (f (ρ, γ / 2)) (f (ρ, γ)) := by ring
  have hpyL : (ρ / 2, y) ∈ positiveQuadrant := mem_posQuad (by linarith) (by linarith)
  have hpyR : (ρ, y) ∈ positiveQuadrant := mem_posQuad hρ (by linarith)
  rw [← hxy_mid]
  calc f ((1 - α) • (ρ / 2, y) + α • (ρ, y))
      ≤ (1 - α) * f (ρ / 2, y) + α * f (ρ, y) :=
        hf.2 hpyL hpyR (by linarith) hα0 (by ring)
    _ ≤ (1 - α) * max (max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)))
          (max (f (ρ, γ / 2)) (f (ρ, γ))) +
        α * max (max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)))
          (max (f (ρ, γ / 2)) (f (ρ, γ))) := by
        gcongr
        · exact hL.trans (le_max_left _ _)
        · exact hR.trans (le_max_right _ _)
    _ = max (max (f (ρ / 2, γ / 2)) (f (ρ / 2, γ)))
          (max (f (ρ, γ / 2)) (f (ρ, γ))) := by ring

/-- **Theorem B.1 (No singular slope at zero in `d ≥ 3`).**
Convexity of `N_{λ,E}` on `(0,∞)²` alone forces `N_{λ,E} ≥ 0` everywhere, with no
regularity, convexity of `E`, or monotonicity hypothesis. -/
theorem Nfun_nonneg_of_convexOn_ge_three {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (hconv : ConvexOn ℝ positiveQuadrant (Nfun d lam E))
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    0 ≤ Nfun d lam E (ρ, γ) := by
  by_contra! hneg
  set M0 := max (max (Nfun d lam E (ρ / 2, γ / 2)) (Nfun d lam E (ρ / 2, γ)))
    (max (Nfun d lam E (ρ, γ / 2)) (Nfun d lam E (ρ, γ)))
  set M := max 0 M0
  have hM0 : 0 ≤ M := le_max_left _ _
  set N0 := Nfun d lam E (ρ, γ)
  have hN0_neg : 0 < -N0 := by linarith
  set τ : ℝ := max 2 (2 * (M / (-N0) + 3))
  have hτ2 : 2 ≤ τ := le_max_left _ _
  have hτ1 : 1 < τ := by linarith
  have hτ0 : 0 < τ := by linarith
  have hτpow_gt : 2 < 2 * τ ^ (d + 2) := by
    have h1 : (1 : ℝ) < τ ^ (d + 2) := one_lt_pow₀ hτ1 (by omega)
    linarith
  set θ : ℝ := (2 * τ ^ (d + 2))⁻¹
  have hθ0 : 0 < θ := inv_pos.2 (by positivity)
  have hθhalf : θ < 1 / 2 := by
    rw [inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mθ : 0 < 1 - θ := by linarith
  set x : ℝ := (1 - θ * τ ^ (d + 2)) / (1 - θ) * ρ
  set y : ℝ := (1 - θ * τ ^ d) / (1 - θ) * γ
  have hθ_d2 : θ * τ ^ (d + 2) = 1 / 2 := by simp only [θ]; field_simp
  have hθ_d_le : θ * τ ^ d ≤ 1 / 2 := by
    rw [← hθ_d2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hτ1.le (by omega)) hθ0.le
  have hθ_d_ge : θ ≤ θ * τ ^ d := by
    have hge : (1 : ℝ) ≤ τ ^ d := one_le_pow₀ hτ1.le
    nlinarith
  have hx1 : ρ / 2 ≤ x := by
    simp only [x, hθ_d2]
    have h1 : (1 / 2 : ℝ) ≤ (1 - 1 / 2) / (1 - θ) := by rw [le_div_iff₀ h1mθ]; linarith
    nlinarith
  have hx2 : x ≤ ρ := by
    simp only [x, hθ_d2]
    have h1 : (1 - 1 / 2 : ℝ) / (1 - θ) ≤ 1 := by rw [div_le_one h1mθ]; linarith
    nlinarith
  have hy1 : γ / 2 ≤ y := by
    simp only [y]
    have h1 : (1 / 2 : ℝ) ≤ (1 - θ * τ ^ d) / (1 - θ) := by rw [le_div_iff₀ h1mθ]; linarith
    nlinarith
  have hy2 : y ≤ γ := by
    simp only [y]
    have h1 : (1 - θ * τ ^ d) / (1 - θ) ≤ 1 := by rw [div_le_one h1mθ]; linarith
    nlinarith
  have hNxy : Nfun d lam E (x, y) ≤ M :=
    (convexOn_box_le hconv hρ hγ hx1 hx2 hy1 hy2).trans (le_max_right _ _)
  have hcomb : (1 - θ) • (x, y) + θ • (τ ^ (d + 2) * ρ, τ ^ d * γ) = (ρ, γ) := by
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, x]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, y]; field_simp; ring
  have hmem_xy : (x, y) ∈ positiveQuadrant := mem_posQuad (by linarith) (by linarith)
  have hmem_sc : (τ ^ (d + 2) * ρ, τ ^ d * γ) ∈ positiveQuadrant :=
    mem_posQuad (by positivity) (by positivity)
  have hstep : N0 ≤ (1 - θ) * Nfun d lam E (x, y) +
      θ * Nfun d lam E (τ ^ (d + 2) * ρ, τ ^ d * γ) := by
    show Nfun d lam E (ρ, γ) ≤ _
    rw [← hcomb]
    exact hconv.2 hmem_xy hmem_sc h1mθ.le hθ0.le (by ring)
  rw [Nfun_aniso_scale d lam E hτ0 hρ hγ] at hstep
  have hθ_2d : θ * τ ^ (2 * d) = τ ^ (d - 2) / 2 := by
    simp only [θ]
    have hpow : τ ^ (2 * d) = τ ^ (d + 2) * τ ^ (d - 2) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow]; field_simp
  have hstep2 : N0 ≤ M + τ ^ (d - 2) / 2 * N0 := by
    have h1 : (1 - θ) * Nfun d lam E (x, y) ≤ M := by
      calc (1 - θ) * Nfun d lam E (x, y) ≤ (1 - θ) * M := by gcongr
        _ ≤ 1 * M := by nlinarith
        _ = M := one_mul M
    have h2 : θ * (τ ^ (2 * d) * N0) = τ ^ (d - 2) / 2 * N0 := by rw [← mul_assoc, hθ_2d]
    linarith
  have hpow_ge : τ ≤ τ ^ (d - 2) := by
    calc τ = τ ^ 1 := (pow_one τ).symm
      _ ≤ τ ^ (d - 2) := pow_le_pow_right₀ hτ1.le (by omega)
  have hτ_big : 2 * (M / (-N0) + 3) ≤ τ := le_max_right _ _
  have hM_lt : M < (τ / 2 - 1) * (-N0) := by
    have h1 : M / (-N0) + 1 < τ / 2 - 1 := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hN0_neg
    rw [add_mul, div_mul_cancel₀ M hN0_neg.ne', one_mul] at h2
    linarith
  nlinarith

/-- Corollary of Theorem B.1: in `d ≥ 3`, `E(u) ≥ (λ/2) u` for all `u > 0`. -/
theorem energy_ge_half_lam_ge_three {d : ℕ} (hd : 3 ≤ d) {lam : ℝ} {E : ℝ → ℝ}
    (hconv : ConvexOn ℝ positiveQuadrant (Nfun d lam E)) {u : ℝ} (hu : 0 < u) :
    lam / 2 * u ≤ E u := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by positivity
  set ρ : ℝ := u ^ (-(1 / (d : ℝ)))
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hu _
  have hN := Nfun_nonneg_of_convexOn_ge_three hd hconv hρ one_pos
  have hpow : ρ ^ d = u⁻¹ := by
    simp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu.le]
    have hexp : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
    rw [hexp, Real.rpow_neg_one]
  simp only [Nfun, div_one, one_pow, one_div, hpow, inv_inv, mul_one] at hN
  have h2 := mul_nonneg hu.le hN
  have hu' : u ≠ 0 := hu.ne'
  have : u * (u⁻¹ * E u - lam / 2) = E u - lam / 2 * u := by field_simp
  linarith

/-- Corollary of Theorem B.1: no negative power `-c^q` (`0 < q < 1`) satisfies LMS in `d ≥ 3`. -/
theorem negPower_not_lms_ge_three {d : ℕ} (hd : 3 ≤ d) {q : ℝ} (_hq0 : 0 < q) (hq1 : q < 1)
    (lam : ℝ) : ¬ LMSCondition d lam (fun c => -(c ^ q)) := by
  intro h
  have hge := fun {u : ℝ} (hu : 0 < u) => energy_ge_half_lam_ge_three hd h.1 hu
  set K : ℝ := max 1 (|lam| + 1)
  have hK : 0 < K := by positivity
  set u : ℝ := (1 / K) ^ (1 / (1 - q))
  have hu : 0 < u := Real.rpow_pos_of_pos (by positivity) _
  have hq : 0 < 1 - q := by linarith
  have hpow : u ^ (q - 1) = K := by
    simp only [u]
    rw [← Real.rpow_mul (by positivity)]
    have hexp : 1 / (1 - q) * (q - 1) = -1 := by
      have : (1 - q) ≠ 0 := hq.ne'
      field_simp; ring
    rw [hexp, Real.rpow_neg_one, one_div, inv_inv]
  have h1 := hge hu
  have h2 : u ^ q = u * u ^ (q - 1) := by
    calc u ^ q = u ^ ((q - 1) + 1) := by congr 1; ring
      _ = u ^ (q - 1) * u := Real.rpow_add_one hu.ne' (q - 1)
      _ = u * u ^ (q - 1) := mul_comm _ _
  rw [h2, hpow] at h1
  have hKbig : -lam / 2 < K := by
    have : -lam ≤ |lam| := neg_le_abs lam
    have : |lam| + 1 ≤ K := le_max_right _ _
    linarith
  nlinarith

/-! ### Part 2: Master Duality Theorem for all `d ≠ 0, d ≠ 2` (Theorem B.2) -/

/-- `G(s) = E(s^d) / s^(d-1)` for `s > 0`. -/
noncomputable def Gfun (d : ℕ) (E : ℝ → ℝ) (s : ℝ) : ℝ :=
  E (s ^ d) / s ^ (d - 1)

/-- Dual integrand `Y^2 (E(c)/c) + Y^(1 + 2/d) c^(-1/d)`. -/
noncomputable def dualVal (d : ℕ) (E : ℝ → ℝ) (Y c : ℝ) : ℝ :=
  Y ^ 2 * (E c / c) + Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))

/-- Dual profile `h_E(Y) = inf_{c > 0} (Y^2 E(c)/c + Y^(1 + 2/d) c^(-1/d))`. -/
noncomputable def dualProfile (d : ℕ) (E : ℝ → ℝ) (Y : ℝ) : ℝ :=
  sInf (dualVal d E Y '' Ioi 0)

/-- Elementary perspective equivalence: `G` convex on `(0,∞)` iff `ρ ↦ ρ G(1/ρ)` convex on `(0,∞)`. -/
theorem convexOn_perspective {G : ℝ → ℝ} (hG : ConvexOn ℝ (Ioi 0) G) :
    ConvexOn ℝ (Ioi 0) (fun ρ => ρ * G (1 / ρ)) := by
  refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab => ?_⟩
  have hρ₁' : (0 : ℝ) < ρ₁ := hρ₁
  have hρ₂' : (0 : ℝ) < ρ₂ := hρ₂
  set ρ := a * ρ₁ + b * ρ₂
  have hρ : 0 < ρ := convex_comb_pos hρ₁' hρ₂' ha hb hab
  set α := a * ρ₁ / ρ
  set β := b * ρ₂ / ρ
  have hα : 0 ≤ α := div_nonneg (mul_nonneg ha hρ₁'.le) hρ.le
  have hβ : 0 ≤ β := div_nonneg (mul_nonneg hb hρ₂'.le) hρ.le
  have hαβ : α + β = 1 := by simp only [α, β, ρ]; rw [← add_div, div_self hρ.ne']
  have harg : α • (1 / ρ₁) + β • (1 / ρ₂) = 1 / ρ := by
    simp only [smul_eq_mul, α, β]
    have h1 : a * ρ₁ / ρ * (1 / ρ₁) = a / ρ := by field_simp
    have h2 : b * ρ₂ / ρ * (1 / ρ₂) = b / ρ := by field_simp
    rw [h1, h2, ← add_div, hab]
  have h1ρ₁ : 1 / ρ₁ ∈ Ioi (0 : ℝ) := div_pos one_pos hρ₁'
  have h1ρ₂ : 1 / ρ₂ ∈ Ioi (0 : ℝ) := div_pos one_pos hρ₂'
  have hineq := hG.2 h1ρ₁ h1ρ₂ hα hβ hαβ
  rw [harg] at hineq
  have hmul := mul_le_mul_of_nonneg_left hineq hρ.le
  simp only [smul_eq_mul] at hmul ⊢
  calc ρ * G (1 / ρ) ≤ ρ * (α * G (1 / ρ₁) + β * G (1 / ρ₂)) := hmul
    _ = a * (ρ₁ * G (1 / ρ₁)) + b * (ρ₂ * G (1 / ρ₂)) := by simp only [α, β]; field_simp

theorem convexOn_iff_perspective (G : ℝ → ℝ) :
    ConvexOn ℝ (Ioi 0) G ↔ ConvexOn ℝ (Ioi 0) (fun ρ => ρ * G (1 / ρ)) := by
  constructor
  · exact convexOn_perspective
  · intro h
    have h2 := convexOn_perspective h
    refine h2.congr fun s hs => ?_
    have hs' : s ≠ 0 := (show (0 : ℝ) < s from hs).ne'
    simp [one_div]; field_simp

theorem Nfun_eq_perspective_G {d : ℕ} (hd : d ≠ 0) (E : ℝ → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    Nfun d 0 E (ρ, 1) = ρ * Gfun d E (1 / ρ) := by
  simp only [Nfun, Gfun, div_one, one_pow, zero_div, zero_mul, sub_zero, one_div, inv_pow]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  simp only [Nat.succ_sub_one, pow_succ]
  field_simp

theorem rpow_rho_c_identities {d : ℕ} (hd : d ≠ 0) (E : ℝ → ℝ) {γ ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 < ρ) :
    let c := γ ^ (d + 2) / ρ ^ d
    (ρ / γ) ^ d * E c = γ ^ 2 * (E c / c) ∧
    ρ = γ ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) := by
  intro c
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hc : 0 < c := by positivity
  constructor
  · simp only [c]; rw [div_pow, pow_add]; field_simp
  · simp only [c]
    rw [Real.div_rpow (by positivity) (by positivity),
      ← Real.rpow_natCast γ (d + 2), ← Real.rpow_natCast ρ d,
      ← Real.rpow_mul hγ.le, ← Real.rpow_mul hρ.le]
    have he1 : ((d + 2 : ℕ) : ℝ) * -(1 / (d : ℝ)) = -(1 + 2 / (d : ℝ)) := by
      push_cast; field_simp
    have he2 : (d : ℝ) * -(1 / (d : ℝ)) = -1 := by field_simp
    rw [he1, he2, Real.rpow_neg_one, div_inv_eq_mul, ← mul_assoc,
      ← Real.rpow_add hγ, add_neg_cancel, Real.rpow_zero, one_mul]

/-- Key scaling identity: `inf_{ρ>0} (N_{0,E}(ρ,γ) + ρ z^{1-2/d}) = z^2 h_E(γ/z)`. -/
theorem sInf_Nfun_add_linear {d : ℕ} (hd : d ≠ 0) (E : ℝ → ℝ)
    {z γ : ℝ} (hz : 0 < z) (hγ : 0 < γ) :
    (fun ρ => Nfun d 0 E (ρ, γ) + ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0 =
    (fun v => z ^ 2 * v) '' (dualVal d E (γ / z) '' Ioi 0) := by
  have hd' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd
  have hpow_aux : ∀ c : ℝ, 0 < c →
      z ^ 2 * ((γ / z) ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))) =
        γ ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) * z ^ (1 - 2 / (d : ℝ)) := by
    intro c _
    rw [Real.div_rpow hγ.le hz.le]
    have hz2 : z ^ 2 = z ^ (2 : ℝ) := (Real.rpow_two z).symm
    rw [hz2]
    have hdiv : z ^ (2 : ℝ) / z ^ (1 + 2 / (d : ℝ)) = z ^ (1 - 2 / (d : ℝ)) := by
      rw [← Real.rpow_sub hz]; congr 1; ring
    calc z ^ (2 : ℝ) * (γ ^ (1 + 2 / (d : ℝ)) / z ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))))
        = γ ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) *
            (z ^ (2 : ℝ) / z ^ (1 + 2 / (d : ℝ))) := by ring
      _ = _ := by rw [hdiv]
  ext w
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' : (0 : ℝ) < ρ := hρ
    set c := γ ^ (d + 2) / ρ ^ d
    have hc : 0 < c := by positivity
    refine ⟨dualVal d E (γ / z) c, ⟨c, hc, rfl⟩, ?_⟩
    have ⟨h1, h2⟩ := rpow_rho_c_identities hd E hγ hρ'
    simp only [Nfun, zero_div, zero_mul, sub_zero, dualVal]
    rw [show (ρ / γ) ^ d * E (γ ^ (d + 2) / ρ ^ d) = γ ^ 2 * (E c / c) from h1, h2,
      mul_add, hpow_aux c hc]
    congr 1; field_simp
  · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
    have hc' : (0 : ℝ) < c := hc
    set ρ := γ ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ)))
    have hρ : 0 < ρ := by positivity
    refine ⟨ρ, hρ, ?_⟩
    have hρpow : γ ^ (d + 2) / ρ ^ d = c := by
      have h1 : ρ ^ d = γ ^ (d + 2) * c⁻¹ := by
        simp only [ρ]
        rw [mul_pow, ← Real.rpow_natCast _ d, ← Real.rpow_natCast _ d,
          ← Real.rpow_mul hγ.le, ← Real.rpow_mul hc'.le]
        have he1 : (1 + 2 / (d : ℝ)) * (d : ℝ) = ((d + 2 : ℕ) : ℝ) := by
          push_cast; field_simp
        have he2 : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
        rw [he1, he2, Real.rpow_natCast, Real.rpow_neg_one]
      rw [h1]
      have : γ ^ (d + 2) ≠ 0 := pow_ne_zero _ hγ.ne'
      field_simp
    have ⟨h1, h2⟩ := rpow_rho_c_identities hd E hγ hρ
    rw [hρpow] at h1 h2
    simp only [Nfun, zero_div, zero_mul, sub_zero, dualVal, hρpow]
    rw [h1, h2, mul_add, hpow_aux c hc']
    congr 1; field_simp

theorem sInf_Nfun_add_linear_eq {d : ℕ} (hd : d ≠ 0) (E : ℝ → ℝ)
    {z γ : ℝ} (hz : 0 < z) (hγ : 0 < γ) :
    sInf ((fun ρ => Nfun d 0 E (ρ, γ) + ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) =
      z ^ 2 * dualProfile d E (γ / z) := by
  rw [sInf_Nfun_add_linear hd E hz hγ, dualProfile]
  exact Real.sInf_smul_of_nonneg (sq_nonneg z) _

/-- `IsEnergyDensity E` implies `c ↦ E(c)/c` is monotone on `(0,∞)`. -/
theorem monotoneOn_div_of_isEnergyDensity {E : ℝ → ℝ} (hE : IsEnergyDensity E) :
    MonotoneOn (fun c => E c / c) (Ioi 0) := by
  intro c₁ hc₁ c₂ hc₂ hle
  have hc₁' : (0 : ℝ) < c₁ := hc₁
  have hc₂' : (0 : ℝ) < c₂ := hc₂
  have hslope := hE.convexOn.secant_mono (mem_Ici.2 le_rfl)
    (mem_Ici.2 hc₁'.le) (mem_Ici.2 hc₂'.le) hc₁'.ne' hc₂'.ne' hle
  simpa [hE.map_zero] using hslope

/-- For `d = 1` and `IsEnergyDensity E`, `dualVal 1 E Y` is automatically bounded below on `(0,∞)`. -/
theorem bddBelow_dualVal_one {E : ℝ → ℝ} (hE : IsEnergyDensity E) {Y : ℝ} (hY : 0 < Y) :
    BddBelow (dualVal 1 E Y '' Ioi 0) := by
  have hcont := hE.continuousWithinAt_zero
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hclose⟩ := hcont Y hY
  refine ⟨min 0 (Y ^ 2 * (E δ / δ)), ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have hc' : (0 : ℝ) < c := hc
  simp only [dualVal, Nat.cast_one, div_one]
  have h12 : (1 : ℝ) + 2 = 3 := by norm_num
  rw [h12, show -(1 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hY3 : Y ^ (3 : ℝ) = Y ^ 3 := by simp
  rw [hY3]
  by_cases hcd : c < δ
  · have hmem : c ∈ Ici (0 : ℝ) := hc'.le
    have hdist : dist c 0 < δ := by simpa [Real.dist_eq, abs_of_pos hc'] using hcd
    have hEc := hclose hmem hdist
    rw [hE.map_zero, Real.dist_eq, sub_zero, abs_lt] at hEc
    have hnum : 0 ≤ Y ^ 2 * (E c + Y) / c := div_nonneg (mul_nonneg (sq_nonneg Y) (by linarith)) hc'.le
    have heq : Y ^ 2 * (E c / c) + Y ^ 3 * c⁻¹ = Y ^ 2 * (E c + Y) / c := by field_simp
    rw [heq]
    exact (min_le_left _ _).trans hnum
  · push Not at hcd
    have hmon := monotoneOn_div_of_isEnergyDensity hE hδ hc' hcd
    have hpos : 0 ≤ Y ^ 3 * c⁻¹ := by positivity
    calc min 0 (Y ^ 2 * (E δ / δ)) ≤ Y ^ 2 * (E δ / δ) := min_le_right _ _
      _ ≤ Y ^ 2 * (E c / c) := by gcongr
      _ ≤ Y ^ 2 * (E c / c) + Y ^ 3 * c⁻¹ := by linarith

/-- Elementary 1D subgradient on `(0,∞)` for a convex antitone function (zero Hahn–Banach!). -/
private theorem exists_antitone_subgrad {φ : ℝ → ℝ}
    (hconv : ConvexOn ℝ (Ioi 0) φ) (hanti : AntitoneOn φ (Ioi 0))
    {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) :
    ∃ a : ℝ, a ≤ 0 ∧ ∀ ρ : ℝ, 0 < ρ → φ ρ₀ + a * (ρ - ρ₀) ≤ φ ρ := by
  set S : Set ℝ := (fun ρ => (φ ρ - φ ρ₀) / (ρ - ρ₀)) '' Ioi ρ₀
  have hρ1 : ρ₀ + 1 ∈ Ioi ρ₀ := show ρ₀ < ρ₀ + 1 by linarith
  have hS_ne : S.Nonempty := ⟨(φ (ρ₀ + 1) - φ ρ₀) / ((ρ₀ + 1) - ρ₀), ⟨ρ₀ + 1, hρ1, rfl⟩⟩
  have hleft_le_right : ∀ ρ₁ : ℝ, 0 < ρ₁ → ρ₁ < ρ₀ → ∀ ρ₂ : ℝ, ρ₀ < ρ₂ →
      (φ ρ₁ - φ ρ₀) / (ρ₁ - ρ₀) ≤ (φ ρ₂ - φ ρ₀) / (ρ₂ - ρ₀) := by
    intro ρ₁ hρ₁ h10 ρ₂ h02
    exact hconv.secant_mono (show ρ₀ ∈ Ioi 0 from hρ₀) (show ρ₁ ∈ Ioi 0 from hρ₁)
      (show ρ₂ ∈ Ioi 0 from hρ₀.trans h02) h10.ne h02.ne' (h10.trans h02).le
  have hS_bdd : BddBelow S := by
    refine ⟨(φ (ρ₀ / 2) - φ ρ₀) / (ρ₀ / 2 - ρ₀), ?_⟩
    rintro _ ⟨ρ₂, h02, rfl⟩
    exact hleft_le_right (ρ₀ / 2) (by linarith) (by linarith) ρ₂ h02
  set a := sInf S
  refine ⟨a, ?_, ?_⟩
  · have hmem : (φ (ρ₀ + 1) - φ ρ₀) / ((ρ₀ + 1) - ρ₀) ∈ S := ⟨ρ₀ + 1, hρ1, rfl⟩
    have hle : a ≤ (φ (ρ₀ + 1) - φ ρ₀) / ((ρ₀ + 1) - ρ₀) := csInf_le hS_bdd hmem
    have hnum : φ (ρ₀ + 1) - φ ρ₀ ≤ 0 := by
      have := hanti hρ₀ (show (0 : ℝ) < ρ₀ + 1 by linarith) (by linarith)
      linarith
    have hden : (0 : ℝ) < (ρ₀ + 1) - ρ₀ := by linarith
    exact hle.trans (div_nonpos_of_nonpos_of_nonneg hnum hden.le)
  · intro ρ hρ
    rcases lt_trichotomy ρ ρ₀ with hlt | rfl | hgt
    · have hle : (φ ρ - φ ρ₀) / (ρ - ρ₀) ≤ a :=
        le_csInf hS_ne (by rintro _ ⟨ρ₂, h02, rfl⟩; exact hleft_le_right ρ hρ hlt ρ₂ h02)
      have hneg : ρ - ρ₀ < 0 := by linarith
      have hmul := mul_le_mul_of_nonpos_right hle hneg.le
      rw [div_mul_cancel₀ _ hneg.ne] at hmul
      linarith
    · simp
    · have hle : a ≤ (φ ρ - φ ρ₀) / (ρ - ρ₀) := csInf_le hS_bdd ⟨ρ, hgt, rfl⟩
      have hpos : 0 < ρ - ρ₀ := by linarith
      have hmul := mul_le_mul_of_nonneg_right hle hpos.le
      rw [div_mul_cancel₀ _ hpos.ne'] at hmul
      linarith

/-- **Theorem B.2 (Master Duality Theorem for ALL `d ≠ 0, d ≠ 2`, NO `C²` assumed!).** -/
theorem lmsCondition_iff_dualProfile {d : ℕ} (hd0 : d ≠ 0) (hd2 : d ≠ 2)
    {E : ℝ → ℝ} (hE : IsEnergyDensity E) (lam : ℝ) :
    LMSCondition d lam E ↔
      ConvexOn ℝ (Ioi 0) (Gfun d E) ∧
      (∀ Y : ℝ, 0 < Y → BddBelow (dualVal d E Y '' Ioi 0)) ∧
      ConvexOn ℝ (Ioi 0) (fun Y => dualProfile d E Y - lam / 2 * Y ^ 2) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
  have hd_sub2 : (d : ℝ) - 2 ≠ 0 := by
    intro h; apply hd2; exact_mod_cast (show (d : ℝ) = 2 by linarith)
  constructor
  · intro ⟨hconvN, _⟩
    have hGconv : ConvexOn ℝ (Ioi 0) (Gfun d E) := by
      rw [convexOn_iff_perspective]
      have hslice : ConvexOn ℝ (Ioi 0) (fun ρ => Nfun d lam E (ρ, 1)) := by
        refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab => ?_⟩
        have h := hconvN.2 (mem_posQuad hρ₁ one_pos) (mem_posQuad hρ₂ one_pos) ha hb hab
        simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, add_mul, hab] using h
      have hshift : ConvexOn ℝ (Ioi 0) (fun ρ => Nfun d 0 E (ρ, 1)) := by
        have hadd := hslice.add (convexOn_const (lam / 2) (convex_Ioi (0 : ℝ)))
        refine hadd.congr fun ρ _ => ?_
        simp [Nfun]
      exact hshift.congr (fun ρ hρ => Nfun_eq_perspective_G hd0 E hρ)
    have hbdd : ∀ Y : ℝ, 0 < Y → BddBelow (dualVal d E Y '' Ioi 0) := by
      intro Y hY
      by_cases hd1 : d = 1
      · subst hd1; exact bddBelow_dualVal_one hE hY
      · have hd3 : 3 ≤ d := by omega
        refine ⟨lam / 2 * Y ^ 2, ?_⟩
        rintro _ ⟨c, hc, rfl⟩
        have hc' : (0 : ℝ) < c := hc
        have hEc := energy_ge_half_lam_ge_three hd3 hconvN hc'
        have hdiv : lam / 2 ≤ E c / c := by rw [le_div_iff₀ hc']; linarith
        simp only [dualVal]
        have hpos : 0 ≤ Y ^ (1 + 2 / (d : ℝ)) * c ^ (-(1 / (d : ℝ))) := by positivity
        nlinarith [sq_nonneg Y]
    have hdual_conv : ConvexOn ℝ (Ioi 0) (fun Y => dualProfile d E Y - lam / 2 * Y ^ 2) := by
      refine ⟨convex_Ioi 0, fun Y₁ hY₁ Y₂ hY₂ a b ha hb hab => ?_⟩
      have hY₁' : (0 : ℝ) < Y₁ := hY₁
      have hY₂' : (0 : ℝ) < Y₂ := hY₂
      set Y := a * Y₁ + b * Y₂
      have hY : 0 < Y := convex_comb_pos hY₁' hY₂' ha hb hab
      have hrepr : ∀ y : ℝ, 0 < y →
          dualProfile d E y - lam / 2 * y ^ 2 =
            sInf ((fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0) := by
        intro y hy
        have h1 := sInf_Nfun_add_linear_eq hd0 E one_pos hy
        simp only [one_pow, one_mul, div_one, Real.one_rpow, mul_one] at h1
        have hne : ((fun ρ => Nfun d 0 E (ρ, y) + ρ) '' Ioi 0).Nonempty :=
          ⟨Nfun d 0 E (1, y) + 1, 1, mem_Ioi.2 one_pos, rfl⟩
        have hbdd0 : BddBelow ((fun ρ => Nfun d 0 E (ρ, y) + ρ) '' Ioi 0) := by
          have hs := sInf_Nfun_add_linear hd0 E one_pos hy
          simp only [one_pow, one_mul, div_one, Real.one_rpow, mul_one, image_id'] at hs
          rw [hs]; exact hbdd y hy
        have hsInf_shift : sInf ((fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0) =
            sInf ((fun ρ => Nfun d 0 E (ρ, y) + ρ) '' Ioi 0) - lam / 2 * y ^ 2 := by
          have hne_lam : ((fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0).Nonempty :=
            ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
          have hbdd_lam : BddBelow ((fun ρ => Nfun d lam E (ρ, y) + ρ) '' Ioi 0) := by
            obtain ⟨m, hm⟩ := hbdd0
            refine ⟨m - lam / 2 * y ^ 2, ?_⟩
            rintro _ ⟨ρ, hρ, rfl⟩
            have hle := hm ⟨ρ, hρ, rfl⟩
            simp only [Nfun, zero_div, zero_mul, sub_zero] at hle ⊢; linarith
          apply le_antisymm
          · rw [le_sub_iff_add_le]
            refine le_csInf hne ?_
            rintro _ ⟨ρ, hρ, rfl⟩
            have hle := csInf_le hbdd_lam ⟨ρ, hρ, rfl⟩
            simp only [Nfun, zero_div, zero_mul, sub_zero] at hle ⊢; linarith
          · refine le_csInf hne_lam ?_
            rintro _ ⟨ρ, hρ, rfl⟩
            have hle := csInf_le hbdd0 ⟨ρ, hρ, rfl⟩
            simp only [Nfun, zero_div, zero_mul, sub_zero] at hle ⊢; linarith
        rw [hsInf_shift, h1]
      have hbddY : BddBelow ((fun ρ => Nfun d lam E (ρ, Y) + ρ) '' Ioi 0) := by
        have hs := sInf_Nfun_add_linear hd0 E one_pos hY
        simp only [one_pow, one_mul, div_one, Real.one_rpow, mul_one, image_id'] at hs
        have hbdd0 : BddBelow ((fun ρ => Nfun d 0 E (ρ, Y) + ρ) '' Ioi 0) := by
          rw [hs]; exact hbdd Y hY
        obtain ⟨m, hm⟩ := hbdd0
        refine ⟨m - lam / 2 * Y ^ 2, ?_⟩
        rintro _ ⟨ρ, hρ, rfl⟩
        have hle := hm ⟨ρ, hρ, rfl⟩
        simp only [Nfun, zero_div, zero_mul, sub_zero] at hle ⊢
        linarith
      have hpair : ∀ ρ₁ > 0, ∀ ρ₂ > 0,
          dualProfile d E Y - lam / 2 * Y ^ 2 ≤
            a * (Nfun d lam E (ρ₁, Y₁) + ρ₁) + b * (Nfun d lam E (ρ₂, Y₂) + ρ₂) := by
        intro ρ₁ hρ₁ ρ₂ hρ₂
        rw [hrepr Y hY]
        set ρ := a * ρ₁ + b * ρ₂
        have hρ : 0 < ρ := convex_comb_pos hρ₁ hρ₂ ha hb hab
        calc sInf ((fun r => Nfun d lam E (r, Y) + r) '' Ioi 0)
            ≤ Nfun d lam E (ρ, Y) + ρ := csInf_le hbddY ⟨ρ, hρ, rfl⟩
          _ ≤ a * Nfun d lam E (ρ₁, Y₁) + b * Nfun d lam E (ρ₂, Y₂) + (a * ρ₁ + b * ρ₂) := by
              have h := hconvN.2 (mem_posQuad hρ₁ hY₁') (mem_posQuad hρ₂ hY₂') ha hb hab
              simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h
              linarith
          _ = _ := by ring
      dsimp only
      simp only [smul_eq_mul]
      rw [hrepr Y₁ hY₁', hrepr Y₂ hY₂']
      set S₁ := (fun ρ => Nfun d lam E (ρ, Y₁) + ρ) '' Ioi 0
      set S₂ := (fun ρ => Nfun d lam E (ρ, Y₂) + ρ) '' Ioi 0
      have hne1 : S₁.Nonempty := ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
      have hne2 : S₂.Nonempty := ⟨_, 1, mem_Ioi.2 one_pos, rfl⟩
      have hstep1 : ∀ ρ₂ > 0,
          dualProfile d E Y - lam / 2 * Y ^ 2 - b * (Nfun d lam E (ρ₂, Y₂) + ρ₂) ≤
            a * sInf S₁ := by
        intro ρ₂ hρ₂
        rcases ha.eq_or_lt with rfl | ha'
        · simp only [zero_mul]
          have := hpair 1 one_pos ρ₂ hρ₂
          linarith
        · rw [← div_le_iff₀' ha']
          refine le_csInf hne1 ?_
          rintro _ ⟨ρ₁, hρ₁, rfl⟩
          rw [div_le_iff₀' ha']
          linarith [hpair ρ₁ hρ₁ ρ₂ hρ₂]
      rcases hb.eq_or_lt with rfl | hb'
      · simp only [zero_mul, add_zero]
        have hY_eq : Y = a * Y₁ := by simp only [Y]; ring
        have := hstep1 1 one_pos
        simp only [zero_mul, sub_zero] at this
        rw [← hY_eq]
        exact this
      · have hle2 : (dualProfile d E Y - lam / 2 * Y ^ 2 - a * sInf S₁) / b ≤ sInf S₂ := by
          refine le_csInf hne2 ?_
          rintro _ ⟨ρ₂, hρ₂, rfl⟩
          rw [div_le_iff₀ hb']
          linarith [hstep1 ρ₂ hρ₂]
        rw [div_le_iff₀ hb'] at hle2
        linarith
    exact ⟨hGconv, hbdd, hdual_conv⟩
  · intro ⟨hGconv, hbdd, hdual_conv⟩
    have hmonE := monotoneOn_div_of_isEnergyDensity hE
    have hanti0 : ∀ γ > 0, AntitoneOn (fun ρ => Nfun d 0 E (ρ, γ)) (Ioi 0) := by
      intro γ hγ ρ₁ hρ₁ ρ₂ hρ₂ hle
      have hρ₁' : (0 : ℝ) < ρ₁ := hρ₁
      have hρ₂' : (0 : ℝ) < ρ₂ := hρ₂
      have ⟨h1, _⟩ := rpow_rho_c_identities hd0 E hγ hρ₁'
      have ⟨h2, _⟩ := rpow_rho_c_identities hd0 E hγ hρ₂'
      simp only [Nfun, zero_div, zero_mul, sub_zero]
      rw [h1, h2]
      have hc_le : γ ^ (d + 2) / ρ₂ ^ d ≤ γ ^ (d + 2) / ρ₁ ^ d := by gcongr
      have hdiv := hmonE (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) hc_le
      dsimp only at hdiv
      exact mul_le_mul_of_nonneg_left hdiv (sq_nonneg γ)
    have hmonoLMS : ∀ γ : ℝ, 0 < γ →
        AntitoneOn (fun ρ : ℝ => ((d : ℝ) - 1) * Nfun d lam E (ρ, γ)) (Ioi 0) := by
      intro γ hγ ρ₁ hρ₁ ρ₂ hρ₂ hle
      have hd1 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
        have : (1 : ℕ) ≤ d := Nat.pos_of_ne_zero hd0
        exact sub_nonneg.2 (by exact_mod_cast this)
      have h0 := hanti0 γ hγ hρ₁ hρ₂ hle
      simp only [Nfun, zero_div, zero_mul, sub_zero] at h0 ⊢
      nlinarith
    have hconv_rho : ∀ γ > 0, ConvexOn ℝ (Ioi 0) (fun ρ => Nfun d 0 E (ρ, γ)) := by
      intro γ hγ
      have hpersp := (convexOn_iff_perspective (Gfun d E)).1 hGconv
      have h1 : ConvexOn ℝ (Ioi 0) (fun ρ => Nfun d 0 E (ρ, 1)) :=
        hpersp.congr (fun ρ hρ => (Nfun_eq_perspective_G hd0 E hρ).symm)
      set α : ℝ := γ ^ (1 + 2 / (d : ℝ))
      have hα : 0 < α := by positivity
      refine ⟨convex_Ioi 0, fun ρ₁ hρ₁ ρ₂ hρ₂ a b ha hb hab => ?_⟩
      have hscale : ∀ ρ > 0, Nfun d 0 E (ρ, γ) = γ ^ 2 * Nfun d 0 E (ρ / α, 1) := by
        intro ρ hρ
        have hαd : α ^ d = γ ^ (d + 2) := by
          simp only [α, ← Real.rpow_natCast _ d, ← Real.rpow_mul hγ.le]
          have : (1 + 2 / (d : ℝ)) * (d : ℝ) = ((d + 2 : ℕ) : ℝ) := by
            push_cast; field_simp
          rw [this, Real.rpow_natCast]
        simp only [Nfun, div_one, one_pow, zero_div, zero_mul, sub_zero]
        rw [div_pow, div_pow, hαd]
        have hγ0 : γ ≠ 0 := hγ.ne'
        have hρ0 : ρ ≠ 0 := hρ.ne'
        have h1' : 1 / (ρ ^ d / γ ^ (d + 2)) = γ ^ (d + 2) / ρ ^ d := by field_simp
        rw [h1', pow_add]; field_simp
      have hρ₁' : (0 : ℝ) < ρ₁ := hρ₁
      have hρ₂' : (0 : ℝ) < ρ₂ := hρ₂
      have hρm : 0 < a * ρ₁ + b * ρ₂ := convex_comb_pos hρ₁' hρ₂' ha hb hab
      simp only [smul_eq_mul]
      rw [hscale (a * ρ₁ + b * ρ₂) hρm, hscale ρ₁ hρ₁', hscale ρ₂ hρ₂']
      have hstep := h1.2 (show ρ₁ / α ∈ Ioi 0 from div_pos hρ₁' hα)
        (show ρ₂ / α ∈ Ioi 0 from div_pos hρ₂' hα) ha hb hab
      have harg : a • (ρ₁ / α) + b • (ρ₂ / α) = (a * ρ₁ + b * ρ₂) / α := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hstep
      simp only [smul_eq_mul] at hstep
      nlinarith [sq_nonneg γ]
    let F : ℝ → ℝ × ℝ → ℝ := fun z p =>
      z ^ 2 * (dualProfile d E (p.2 / z) - lam / 2 * (p.2 / z) ^ 2) -
        p.1 * z ^ (1 - 2 / (d : ℝ))
    have hF_conv : ∀ z > 0, ConvexOn ℝ positiveQuadrant (F z) := by
      intro z hz
      refine ⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_⟩
      simp only [F, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
      have harg : (a * p₁.2 + b * p₂.2) / z = a * (p₁.2 / z) + b * (p₂.2 / z) := by ring
      rw [harg]
      have h1 := hdual_conv.2 (show p₁.2 / z ∈ Ioi 0 from div_pos hp₁.2 hz)
        (show p₂.2 / z ∈ Ioi 0 from div_pos hp₂.2 hz) ha hb hab
      simp only [smul_eq_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg z)
      linarith
    have hF_le : ∀ z > 0, ∀ p ∈ positiveQuadrant, F z p ≤ Nfun d lam E p := by
      intro z hz p hp
      rcases p with ⟨ρ, γ⟩
      have hρ : 0 < ρ := hp.1
      have hγ : 0 < γ := hp.2
      have hinf := sInf_Nfun_add_linear_eq hd0 E hz hγ
      have hbdd' : BddBelow ((fun r => Nfun d 0 E (r, γ) + r * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
        rw [sInf_Nfun_add_linear hd0 E hz hγ]
        obtain ⟨m, hm⟩ := hbdd (γ / z) (div_pos hγ hz)
        refine ⟨z ^ 2 * m, ?_⟩
        rintro _ ⟨v, hv, rfl⟩
        exact mul_le_mul_of_nonneg_left (hm hv) (sq_nonneg z)
      have hle : z ^ 2 * dualProfile d E (γ / z) ≤ Nfun d 0 E (ρ, γ) + ρ * z ^ (1 - 2 / (d : ℝ)) := by
        rw [← hinf]
        exact csInf_le hbdd' ⟨ρ, hρ, rfl⟩
      simp only [F, Nfun, zero_div, zero_mul, sub_zero] at hle ⊢
      have hquad : z ^ 2 * (lam / 2 * (γ / z) ^ 2) = lam / 2 * γ ^ 2 := by
        have hz' : z ≠ 0 := hz.ne'; field_simp
      linarith
    have hF_approx : ∀ p ∈ positiveQuadrant, ∀ ε > 0, ∃ z > 0, Nfun d lam E p - ε ≤ F z p := by
      intro ⟨ρ₀, γ⟩ ⟨hρ₀, hγ⟩ ε hε
      have hρ₀' : (0 : ℝ) < ρ₀ := hρ₀
      have hγ' : (0 : ℝ) < γ := hγ
      obtain ⟨a, ha0, hsub⟩ := exists_antitone_subgrad (hconv_rho γ hγ') (hanti0 γ hγ') hρ₀'
      rcases ha0.lt_or_eq with ha_neg | rfl
      · set z : ℝ := (-a) ^ ((d : ℝ) / ((d : ℝ) - 2))
        have hz : 0 < z := Real.rpow_pos_of_pos (by linarith) _
        have hzpow : z ^ (1 - 2 / (d : ℝ)) = -a := by
          simp only [z, ← Real.rpow_mul (show 0 ≤ -a by linarith)]
          have hexp : (d : ℝ) / ((d : ℝ) - 2) * (1 - 2 / (d : ℝ)) = 1 := by
            have hd' : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
          rw [hexp, Real.rpow_one]
        refine ⟨z, hz, ?_⟩
        have hinf_ge : Nfun d 0 E (ρ₀, γ) + ρ₀ * z ^ (1 - 2 / (d : ℝ)) ≤
            z ^ 2 * dualProfile d E (γ / z) := by
          rw [← sInf_Nfun_add_linear_eq hd0 E hz hγ']
          refine le_csInf ⟨_, ρ₀, hρ₀', rfl⟩ ?_
          rintro _ ⟨ρ, hρ, rfl⟩
          rw [hzpow]; linarith [hsub ρ hρ]
        simp only [F, Nfun, zero_div, zero_mul, sub_zero] at hinf_ge ⊢
        have hquad : z ^ 2 * (lam / 2 * (γ / z) ^ 2) = lam / 2 * γ ^ 2 := by
          have hz' : z ≠ 0 := hz.ne'; field_simp
        linarith
      · set t : ℝ := ε / ρ₀
        have ht : 0 < t := div_pos hε hρ₀'
        set z : ℝ := t ^ ((d : ℝ) / ((d : ℝ) - 2))
        have hz : 0 < z := Real.rpow_pos_of_pos ht _
        have hzpow : z ^ (1 - 2 / (d : ℝ)) = t := by
          simp only [z, ← Real.rpow_mul ht.le]
          have hexp : (d : ℝ) / ((d : ℝ) - 2) * (1 - 2 / (d : ℝ)) = 1 := by
            have hd' : (d : ℝ) ≠ 0 := hd_pos.ne'; field_simp
          rw [hexp, Real.rpow_one]
        refine ⟨z, hz, ?_⟩
        have hinf_ge : Nfun d 0 E (ρ₀, γ) ≤ z ^ 2 * dualProfile d E (γ / z) := by
          rw [← sInf_Nfun_add_linear_eq hd0 E hz hγ']
          refine le_csInf ⟨_, ρ₀, hρ₀', rfl⟩ ?_
          rintro _ ⟨ρ, hρ, rfl⟩
          have hρ' : (0 : ℝ) < ρ := hρ
          have h1 := hsub ρ hρ'
          simp only [zero_mul, add_zero] at h1
          have h2 : 0 ≤ ρ * z ^ (1 - 2 / (d : ℝ)) := mul_nonneg hρ'.le (Real.rpow_nonneg hz.le _)
          linarith
        simp only [F, Nfun, zero_div, zero_mul, sub_zero] at hinf_ge ⊢
        have hquad : z ^ 2 * (lam / 2 * (γ / z) ^ 2) = lam / 2 * γ ^ 2 := by
          have hz' : z ≠ 0 := hz.ne'; field_simp
        have hρt : ρ₀ * z ^ (1 - 2 / (d : ℝ)) = ε := by
          rw [hzpow]; simp only [t]; exact mul_div_cancel₀ ε hρ₀'.ne'
        linarith
    refine ⟨⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_⟩, hmonoLMS⟩
    set pm := a • p₁ + b • p₂
    have hpm : pm ∈ positiveQuadrant := ((convex_Ioi 0).prod (convex_Ioi 0)) hp₁ hp₂ ha hb hab
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨z, hz, happrox⟩ := hF_approx pm hpm ε hε
    have hcv := (hF_conv z hz).2 hp₁ hp₂ ha hb hab
    have h1 := hF_le z hz p₁ hp₁
    have h2 := hF_le z hz p₂ hp₂
    simp only [smul_eq_mul] at hcv ⊢
    nlinarith

/-! ### Part 3: Obstruction 1 — Every `d = 2` hinge `G_b(s) = (s - b)_+` fails for all `λ` in `d ≥ 3` -/

/-- The `d = 2` extreme hinge lifted to dimension `d`: `E(c) = c^{(d-1)/d} max(c^{1/d} - b, 0)`. -/
noncomputable def hingeE (d : ℕ) (b c : ℝ) : ℝ :=
  if c ≤ b ^ d then 0 else c - b * c ^ (((d : ℝ) - 1) / (d : ℝ))

/-- For `d ≥ 3` and `b > 0`, `hingeE d b` fails `LMSCondition d lam` for **every** `lam : ℝ`. -/
theorem hinge_not_lms_ge_three {d : ℕ} (hd : 3 ≤ d) {b : ℝ} (hb : 0 < b) (lam : ℝ) :
    ¬ LMSCondition d lam (hingeE d b) := by
  intro ⟨hconvN, _⟩
  set γ₀ : ℝ := (2 * b) ^ ((d : ℝ) / ((d : ℝ) + 2))
  have hγ₀ : 0 < γ₀ := Real.rpow_pos_of_pos (by positivity) _
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hγ₀_pow : γ₀ ^ (d + 2) = (2 * b) ^ d := by
    simp only [γ₀, ← Real.rpow_natCast _ (d + 2), ← Real.rpow_natCast (2 * b) d,
      ← Real.rpow_mul (show 0 ≤ 2 * b by positivity)]
    congr 1; push_cast; field_simp
  have hformula : ∀ ρ γ : ℝ, 0 < ρ → 0 < γ → b ^ d < γ ^ (d + 2) / ρ ^ d →
      Nfun d lam (hingeE d b) (ρ, γ) =
        (1 - lam / 2) * γ ^ 2 - b * ρ * γ ^ (((d : ℝ) - 2) / (d : ℝ)) := by
    intro ρ γ hρ hγ hgt
    simp only [Nfun, hingeE, not_le.2 hgt, ↓reduceIte]
    have h1 : (ρ / γ) ^ d * (γ ^ (d + 2) / ρ ^ d) = γ ^ 2 := by
      rw [div_pow, pow_add]; field_simp
    have h2 : (ρ / γ) ^ d * (γ ^ (d + 2) / ρ ^ d) ^ (((d : ℝ) - 1) / (d : ℝ)) =
        ρ * γ ^ (((d : ℝ) - 2) / (d : ℝ)) := by
      rw [div_pow, Real.div_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast ρ d, ← Real.rpow_natCast γ d,
        ← Real.rpow_natCast γ (d + 2), ← Real.rpow_mul hγ.le, ← Real.rpow_mul hρ.le]
      have he1 : ((d + 2 : ℕ) : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) - (d : ℝ) =
          ((d : ℝ) - 2) / (d : ℝ) := by
        push_cast; field_simp; ring
      have he2 : (d : ℝ) * (((d : ℝ) - 1) / (d : ℝ)) = (d : ℝ) - 1 := by field_simp
      rw [he2]
      have hρ1 : ρ ^ (d : ℝ) / ρ ^ ((d : ℝ) - 1) = ρ := by
        rw [← Real.rpow_sub hρ, show (d : ℝ) - ((d : ℝ) - 1) = 1 by ring, Real.rpow_one]
      have hγ1 : γ ^ (((d + 2 : ℕ) : ℝ) * (((d : ℝ) - 1) / (d : ℝ))) / γ ^ (d : ℝ) =
          γ ^ (((d : ℝ) - 2) / (d : ℝ)) := by
        rw [← Real.rpow_sub hγ, he1]
      calc ρ ^ (d : ℝ) / γ ^ (d : ℝ) *
            (γ ^ (((d + 2 : ℕ) : ℝ) * (((d : ℝ) - 1) / (d : ℝ))) / ρ ^ ((d : ℝ) - 1))
          = (ρ ^ (d : ℝ) / ρ ^ ((d : ℝ) - 1)) *
            (γ ^ (((d + 2 : ℕ) : ℝ) * (((d : ℝ) - 1) / (d : ℝ))) / γ ^ (d : ℝ)) := by ring
        _ = _ := by rw [hρ1, hγ1]
    rw [mul_sub, h1, ← mul_assoc, mul_comm ((ρ / γ) ^ d) b, mul_assoc, h2]
    ring
  set p : ℝ := ((d : ℝ) - 2) / (d : ℝ)
  have hp_pos : 0 < p := div_pos (by linarith) hd_pos
  have hcross_pos : 0 < 2 * b * p * γ₀ ^ (p - 1) := by positivity
  set C0 : ℝ := 2 * (1 - lam / 2) - b * p * (p - 1) * γ₀ ^ (p - 2)
  set M : ℝ := (|C0| + 1) / (2 * b * p * γ₀ ^ (p - 1))
  have hg2_neg : C0 - 2 * b * M * p * γ₀ ^ (p - 1) < 0 := by
    have hM : 2 * b * M * p * γ₀ ^ (p - 1) = |C0| + 1 := by simp only [M]; field_simp
    have : C0 ≤ |C0| := le_abs_self C0
    linarith
  let g : ℝ → ℝ := fun t => (1 - lam / 2) * (γ₀ + t) ^ 2 - b * (1 + M * t) * (γ₀ + t) ^ p
  let g1 : ℝ → ℝ := fun t =>
    2 * (1 - lam / 2) * (γ₀ + t) -
      b * (M * (γ₀ + t) ^ p + (1 + M * t) * (p * (γ₀ + t) ^ (p - 1)))
  let g2 : ℝ → ℝ := fun t =>
    2 * (1 - lam / 2) -
      b * (2 * M * p * (γ₀ + t) ^ (p - 1) + (1 + M * t) * (p * (p - 1) * (γ₀ + t) ^ (p - 2)))
  have hg1 : ∀ t : ℝ, 0 < γ₀ + t → HasDerivAt g (g1 t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s => γ₀ + s) 1 t := (hasDerivAt_id t).const_add γ₀
    have hsq : HasDerivAt (fun s => (1 - lam / 2) * (γ₀ + s) ^ 2)
        (2 * (1 - lam / 2) * (γ₀ + t)) t := by
      convert ((hlin.pow 2).const_mul (1 - lam / 2)) using 1; ring
    have hMlin : HasDerivAt (fun s => 1 + M * s) M t := by
      simpa using ((hasDerivAt_id t).const_mul M).const_add 1
    have hrp : HasDerivAt (fun s => (γ₀ + s) ^ p) (p * (γ₀ + t) ^ (p - 1)) t := by
      convert hlin.rpow_const (Or.inl ht.ne') using 1; ring
    have hprod : HasDerivAt (fun s => b * (1 + M * s) * (γ₀ + s) ^ p)
        (b * (M * (γ₀ + t) ^ p + (1 + M * t) * (p * (γ₀ + t) ^ (p - 1)))) t := by
      have h := (hMlin.mul hrp).const_mul b
      have hfun : (fun s => b * (1 + M * s) * (γ₀ + s) ^ p) =
          (fun s => b * ((1 + M * s) * (γ₀ + s) ^ p)) := by ext s; ring
      rw [hfun]
      exact h.congr_deriv (by ring)
    exact hsq.sub hprod
  have hg2 : ∀ t : ℝ, 0 < γ₀ + t → HasDerivAt g1 (g2 t) t := by
    intro t ht
    have hlin : HasDerivAt (fun s => γ₀ + s) 1 t := (hasDerivAt_id t).const_add γ₀
    have hMlin : HasDerivAt (fun s => 1 + M * s) M t := by
      simpa using ((hasDerivAt_id t).const_mul M).const_add 1
    have hrp1 : HasDerivAt (fun s => (γ₀ + s) ^ p) (p * (γ₀ + t) ^ (p - 1)) t := by
      convert hlin.rpow_const (Or.inl ht.ne') using 1; ring
    have hrp2 : HasDerivAt (fun s => (γ₀ + s) ^ (p - 1))
        ((p - 1) * (γ₀ + t) ^ (p - 2)) t := by
      convert hlin.rpow_const (Or.inl ht.ne') using 1
      have : p - 1 - 1 = p - 2 := by ring
      rw [this]; ring
    have hA : HasDerivAt (fun s => 2 * (1 - lam / 2) * (γ₀ + s)) (2 * (1 - lam / 2)) t := by
      convert (hlin.const_mul (2 * (1 - lam / 2))) using 1; ring
    have hB1 : HasDerivAt (fun s => M * (γ₀ + s) ^ p) (M * (p * (γ₀ + t) ^ (p - 1))) t :=
      hrp1.const_mul M
    have hB2 : HasDerivAt (fun s => (1 + M * s) * (p * (γ₀ + s) ^ (p - 1)))
        (M * (p * (γ₀ + t) ^ (p - 1)) + (1 + M * t) * (p * ((p - 1) * (γ₀ + t) ^ (p - 2)))) t :=
      hMlin.mul (hrp2.const_mul p)
    exact (hA.sub ((hB1.add hB2).const_mul b)).congr_deriv (by simp only [g2]; ring)
  have hopen : IsOpen {t : ℝ | 0 < 1 + M * t ∧ 0 < γ₀ + t ∧
      b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} := by
    have h1 : IsOpen {t : ℝ | 0 < 1 + M * t} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
    have h2 : IsOpen {t : ℝ | 0 < γ₀ + t} :=
      isOpen_lt continuous_const (continuous_const.add continuous_id)
    have h3 : IsOpen {t : ℝ | 0 < 1 + M * t ∧
        b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} := by
      have : {t : ℝ | 0 < 1 + M * t ∧ b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} =
          {t : ℝ | 0 < 1 + M * t} ∩
          {t : ℝ | b ^ d * (1 + M * t) ^ d < (γ₀ + t) ^ (d + 2)} := by
        ext t; simp only [mem_inter_iff, mem_ofPred_eq]
        constructor
        · rintro ⟨ht1, ht3⟩; exact ⟨ht1, (lt_div_iff₀ (pow_pos ht1 d)).1 ht3⟩
        · rintro ⟨ht1, ht3⟩; exact ⟨ht1, (lt_div_iff₀ (pow_pos ht1 d)).2 ht3⟩
      rw [this]
      exact h1.inter (isOpen_lt
        (continuous_const.mul ((continuous_const.add (continuous_const.mul continuous_id)).pow d))
        ((continuous_const.add continuous_id).pow (d + 2)))
    have : {t : ℝ | 0 < 1 + M * t ∧ 0 < γ₀ + t ∧ b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} =
        {t : ℝ | 0 < γ₀ + t} ∩
        {t : ℝ | 0 < 1 + M * t ∧ b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} := by
      ext t; simp only [mem_inter_iff, mem_ofPred_eq]; tauto
    rw [this]; exact h2.inter h3
  have h0_mem : (0 : ℝ) ∈ {t : ℝ | 0 < 1 + M * t ∧ 0 < γ₀ + t ∧
      b ^ d < (γ₀ + t) ^ (d + 2) / (1 + M * t) ^ d} := by
    simp only [mem_ofPred_eq, mul_zero, add_zero, one_pow, div_one, hγ₀_pow]
    exact ⟨one_pos, hγ₀, pow_lt_pow_left₀ (by linarith) hb.le (by omega)⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 h0_mem
  have hg_conv : ConvexOn ℝ (Metric.ball (0 : ℝ) δ) g := by
    refine ⟨convex_ball 0 δ, fun s hs t ht α β hα hβ hαβ => ?_⟩
    have hm : α • s + β • t ∈ Metric.ball (0 : ℝ) δ := convex_ball 0 δ hs ht hα hβ hαβ
    obtain ⟨hs1, hs2, hs3⟩ := hball hs
    obtain ⟨ht1, ht2, ht3⟩ := hball ht
    obtain ⟨hm1, hm2, hm3⟩ := hball hm
    have hg_eq : ∀ r : ℝ, 0 < 1 + M * r → 0 < γ₀ + r →
        b ^ d < (γ₀ + r) ^ (d + 2) / (1 + M * r) ^ d →
        g r = Nfun d lam (hingeE d b) (1 + M * r, γ₀ + r) := fun r hr1 hr2 hr3 =>
      (hformula (1 + M * r) (γ₀ + r) hr1 hr2 hr3).symm
    rw [hg_eq _ hm1 hm2 hm3, hg_eq _ hs1 hs2 hs3, hg_eq _ ht1 ht2 ht3]
    have hpt : (1 + M * (α • s + β • t), γ₀ + (α • s + β • t)) =
        α • (1 + M * s, γ₀ + s) + β • (1 + M * t, γ₀ + t) := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]; linear_combination -hαβ
      · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]; linear_combination -γ₀ * hαβ
    rw [hpt]
    exact hconvN.2 (mem_posQuad hs1 hs2) (mem_posQuad ht1 ht2) hα hβ hαβ
  have hg2_nonneg : 0 ≤ g2 0 :=
    second_deriv_nonneg_of_convexOn Metric.isOpen_ball (Metric.mem_ball_self hδ) hg_conv
      (fun t ht => hg1 t (hball ht).2.1) (hg2 0 (by simpa using hγ₀))
  have hg2_eq : g2 0 = C0 - 2 * b * M * p * γ₀ ^ (p - 1) := by
    simp only [g2, C0, mul_zero, add_zero, one_mul]; ring
  linarith

/-! ### Part 4: Universal Extreme Function `Ψ_d` (Theorem B.4) -/

/-- Universal extreme function `Ψ_d(x) = sup_{w ∈ (0,1)} (x (w - w²) - w^{1 - 2/d})`. -/
noncomputable def psiD (d : ℕ) (x : ℝ) : ℝ :=
  sSup ((fun w : ℝ => x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) '' Ioo 0 1)

/-- The energy built from `Ψ_d`: `E_{Ψ_d}(c) = c^{(d-1)/d} Ψ_d(c^{1/d})`. -/
noncomputable def energyPsiD (d : ℕ) (c : ℝ) : ℝ :=
  if c ≤ 0 then 0 else c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ)))

/-- The defining supremum of the universal profile is bounded above. -/
theorem psiD_bddAbove (d : ℕ) (x : ℝ) :
    BddAbove ((fun w : ℝ => x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) '' Ioo 0 1) := by
  refine ⟨max x 0 / 4, ?_⟩
  rintro _ ⟨w, ⟨hw0, hw1⟩, rfl⟩
  have hq1 : 0 ≤ w - w ^ 2 := by nlinarith
  have hq2 : w - w ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have hwp : 0 ≤ w ^ (1 - 2 / (d : ℝ)) := Real.rpow_nonneg hw0.le _
  have hmx0 : 0 ≤ max x 0 := le_max_right x 0
  calc x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))
      ≤ max x 0 * (w - w ^ 2) := by nlinarith [le_max_left x 0]
    _ ≤ max x 0 * (1 / 4) := by nlinarith
    _ = max x 0 / 4 := by ring

/-- The universal profile is nonnegative in dimension at least three. -/
theorem psiD_nonneg {d : ℕ} (hd : 3 ≤ d) (x : ℝ) : 0 ≤ psiD d x := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hp_pos : (0 : ℝ) < 1 - 2 / (d : ℝ) := by rw [sub_pos, div_lt_one hd0]; linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : Tendsto (fun w : ℝ => x * (w - w ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ => x * (w - w ^ 2)) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 : Tendsto (fun w : ℝ => w ^ (1 - 2 / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun w : ℝ => w ^ (1 - 2 / (d : ℝ))) :=
      Real.continuous_rpow_const hp_pos.le
    simpa [Real.zero_rpow hp_pos.ne'] using
      (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have htend : Tendsto (fun w : ℝ => x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.sub h2
  have hev : ∀ᶠ w in 𝓝[>] 0, -ε < x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)) :=
    htend.eventually (Ioi_mem_nhds (by linarith))
  obtain ⟨w, hw_gt, hw_Ioo⟩ := (hev.and (Ioo_mem_nhdsGT one_pos)).exists
  have hle : x * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)) ≤ psiD d x :=
    le_csSup (psiD_bddAbove d x) ⟨w, hw_Ioo, rfl⟩
  linarith

/-- The universal profile is at most a quarter of its nonnegative argument. -/
theorem psiD_le_quarter (d : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    psiD d x ≤ x / 4 := by
  refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨w, ⟨hw0, _⟩, rfl⟩
  have hq2 : w - w ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (w - 1 / 2)]
  have hwp : 0 ≤ w ^ (1 - 2 / (d : ℝ)) := Real.rpow_nonneg hw0.le _
  nlinarith

/-- Upper envelope of affine functions defining the transformed extreme energy on the positive quadrant. -/
theorem Nfun_energyPsiD_eq_sSup {d : ℕ} (hd : 3 ≤ d) (ρ : ℝ) (hρ : 0 < ρ)
    (γ : ℝ) (hγ : 0 < γ) :
    Nfun d 0 (energyPsiD d) (ρ, γ) =
      sSup ((fun z : ℝ => z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
  set c := γ ^ (d + 2) / ρ ^ d with hc_def
  have hc : 0 < c := by positivity
  have ⟨h1, h2⟩ := rpow_rho_c_identities (by omega : d ≠ 0) (energyPsiD d) hγ hρ
  simp only [Nfun, zero_div, zero_mul, sub_zero]
  rw [h1, ← hc_def]
  simp only [energyPsiD, not_le.2 hc, ↓reduceIte]
  have hcs : c ^ (((d : ℝ) - 1) / (d : ℝ)) / c = c ^ (-(1 / (d : ℝ))) := by
    have : c = c ^ (1 : ℝ) := (Real.rpow_one c).symm
    nth_rw 2 [this]
    rw [← Real.rpow_sub hc]
    congr 1; field_simp; ring
  have h_s : c ^ (1 / (d : ℝ)) = γ ^ (1 + 2 / (d : ℝ)) / ρ := by
    have hρ0 : ρ ≠ 0 := hρ.ne'
    have hmul : ρ * c ^ (1 / (d : ℝ)) = γ ^ (1 + 2 / (d : ℝ)) := by
      rw [h2, mul_assoc, ← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero, mul_one]
    exact (eq_div_iff hρ0).2 (by linarith)
  have hpref : γ ^ 2 * (c ^ (((d : ℝ) - 1) / (d : ℝ)) / c) = ρ * γ ^ (1 - 2 / (d : ℝ)) := by
    have hexp2 : (1 + 2 / (d : ℝ)) + (1 - 2 / (d : ℝ)) = 2 := by ring
    have hγ2 : γ ^ (1 + 2 / (d : ℝ)) * γ ^ (1 - 2 / (d : ℝ)) = γ ^ 2 := by
      rw [← Real.rpow_add hγ, hexp2, Real.rpow_two]
    rw [hcs, h2, mul_right_comm, hγ2]
  have hlhs : γ ^ 2 * (c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ))) / c) =
      (ρ * γ ^ (1 - 2 / (d : ℝ))) • psiD d (γ ^ (1 + 2 / (d : ℝ)) / ρ) := by
    simp only [smul_eq_mul]
    rw [← h_s, mul_div_right_comm, ← mul_assoc, hpref]
  rw [hlhs, psiD, ← Real.sSup_smul_of_nonneg (by positivity), ← Set.image_smul, Set.image_image]
  have hbdd_z : BddAbove ((fun z : ℝ => z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
    refine ⟨γ ^ 2 / 4, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (0 : ℝ) < z := hz
    have hzp : 0 ≤ ρ * z ^ (1 - 2 / (d : ℝ)) := mul_nonneg hρ.le (Real.rpow_nonneg hz'.le _)
    nlinarith [sq_nonneg (z - γ / 2)]
  apply le_antisymm
  · refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨hw0, _⟩, rfl⟩
    refine le_csSup hbdd_z ⟨γ * w, mul_pos hγ hw0, ?_⟩
    simp only [smul_eq_mul]
    rw [Real.mul_rpow hγ.le hw0.le]
    have hγ2 : γ ^ (1 - 2 / (d : ℝ)) * γ ^ (1 + 2 / (d : ℝ)) = γ ^ 2 := by
      rw [← Real.rpow_add hγ, show (1 - 2 / (d : ℝ)) + (1 + 2 / (d : ℝ)) = 2 by ring, Real.rpow_two]
    have hρ0 : ρ ≠ 0 := hρ.ne'
    calc γ * w * γ - (γ * w) ^ 2 - ρ * (γ ^ (1 - 2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ)))
        = γ ^ 2 * (w - w ^ 2) - ρ * γ ^ (1 - 2 / (d : ℝ)) * w ^ (1 - 2 / (d : ℝ)) := by ring
      _ = ρ * γ ^ (1 - 2 / (d : ℝ)) * (γ ^ (1 + 2 / (d : ℝ)) / ρ * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) := by
          rw [← hγ2]; field_simp
  · refine csSup_le ⟨_, γ / 2, show (0 : ℝ) < γ / 2 by linarith, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hz' : (0 : ℝ) < z := hz
    have hbdd_w' : BddAbove ((fun w => (ρ * γ ^ (1 - 2 / (d : ℝ))) •
        (γ ^ (1 + 2 / (d : ℝ)) / ρ * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)))) '' Ioo 0 1) := by
      obtain ⟨M, hM⟩ := psiD_bddAbove d (γ ^ (1 + 2 / (d : ℝ)) / ρ)
      refine ⟨(ρ * γ ^ (1 - 2 / (d : ℝ))) * M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      exact mul_le_mul_of_nonneg_left (hM ⟨w, hw, rfl⟩) (by positivity)
    by_cases hlt : z < γ
    · set w := z / γ
      have hw : w ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz' hγ, (div_lt_one hγ).2 hlt⟩
      refine le_csSup hbdd_w' ⟨w, hw, ?_⟩
      simp only [smul_eq_mul, w]
      have hz_eq : γ * (z / γ) = z := mul_div_cancel₀ z hγ.ne'
      have hzw : γ ^ (1 - 2 / (d : ℝ)) * (z / γ) ^ (1 - 2 / (d : ℝ)) = z ^ (1 - 2 / (d : ℝ)) := by
        rw [← Real.mul_rpow hγ.le (div_pos hz' hγ).le, hz_eq]
      have hγ2 : γ ^ (1 - 2 / (d : ℝ)) * γ ^ (1 + 2 / (d : ℝ)) = γ ^ 2 := by
        rw [← Real.rpow_add hγ, show (1 - 2 / (d : ℝ)) + (1 + 2 / (d : ℝ)) = 2 by ring, Real.rpow_two]
      have hρ0 : ρ ≠ 0 := hρ.ne'
      have hγ0 : γ ≠ 0 := hγ.ne'
      calc ρ * γ ^ (1 - 2 / (d : ℝ)) *
            (γ ^ (1 + 2 / (d : ℝ)) / ρ * (z / γ - (z / γ) ^ 2) - (z / γ) ^ (1 - 2 / (d : ℝ)))
          = (γ ^ (1 - 2 / (d : ℝ)) * γ ^ (1 + 2 / (d : ℝ))) * (z / γ - (z / γ) ^ 2) -
            ρ * (γ ^ (1 - 2 / (d : ℝ)) * (z / γ) ^ (1 - 2 / (d : ℝ))) := by field_simp
        _ = γ ^ 2 * (z / γ - (z / γ) ^ 2) - ρ * z ^ (1 - 2 / (d : ℝ)) := by rw [hγ2, hzw]
        _ = z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ)) := by field_simp
    · push Not at hlt
      have hle0 : z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ)) ≤ 0 := by
        have h1 : z * γ - z ^ 2 ≤ 0 := by nlinarith
        have h2 : 0 ≤ ρ * z ^ (1 - 2 / (d : ℝ)) := mul_nonneg hρ.le (Real.rpow_nonneg hz'.le _)
        linarith
      have hnn : 0 ≤ sSup ((fun w => (ρ * γ ^ (1 - 2 / (d : ℝ))) •
          (γ ^ (1 + 2 / (d : ℝ)) / ρ * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)))) '' Ioo 0 1) := by
        rw [← Set.image_image, Set.image_smul, Real.sSup_smul_of_nonneg (by positivity)]
        exact mul_nonneg (by positivity) (psiD_nonneg hd _)
      exact hle0.trans hnn

/-- **Theorem B.4 (Universal extreme function `Ψ_d` satisfies `LMSCondition d 0` in all `d ≥ 3`)**. -/
theorem energyPsiD_lms_zero {d : ℕ} (hd : 3 ≤ d) :
    IsEnergyDensity (energyPsiD d) ∧ LMSCondition d 0 (energyPsiD d) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1_pos : (0 : ℝ) < ((d : ℝ) - 1) / (d : ℝ) := div_pos (by linarith) hd_pos
  have hdm1_lt1 : ((d : ℝ) - 1) / (d : ℝ) < 1 := by rw [div_lt_one hd_pos]; linarith
  have hE_eq_sSup : ∀ c : ℝ, 0 ≤ c →
      energyPsiD d c = sSup ((fun w : ℝ => max 0 ((w - w ^ 2) * c -
        w ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)))) '' Ioo 0 1) := by
    intro c hc
    rcases hc.eq_or_lt with rfl | hc_pos
    · simp only [energyPsiD, le_refl, ↓reduceIte, mul_zero, Real.zero_rpow hdm1_pos.ne', sub_zero,
        max_self]
      have hne : (Ioo (0 : ℝ) 1).Nonempty := ⟨(1 / 2 : ℝ), by norm_num, by norm_num⟩
      rw [hne.image_const (0 : ℝ), csSup_singleton]
    · simp only [energyPsiD, not_le.2 hc_pos, ↓reduceIte]
      have hc_eq : c ^ (((d : ℝ) - 1) / (d : ℝ)) * c ^ (1 / (d : ℝ)) = c := by
        rw [← Real.rpow_add hc_pos]
        have : ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) = 1 := by field_simp; ring
        rw [this, Real.rpow_one]
      have hnonneg : 0 ≤ c ^ (((d : ℝ) - 1) / (d : ℝ)) := Real.rpow_nonneg hc_pos.le _
      have h1 : c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ))) =
          sSup ((fun w : ℝ => (w - w ^ 2) * c -
            w ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ))) '' Ioo 0 1) := by
        change c ^ (((d : ℝ) - 1) / (d : ℝ)) • psiD d (c ^ (1 / (d : ℝ))) = _
        rw [psiD, ← Real.sSup_smul_of_nonneg hnonneg, ← Set.image_smul, Set.image_image]
        congr 1; ext v; simp only [mem_image, smul_eq_mul]
        have halg : ∀ w : ℝ, c ^ (((d : ℝ) - 1) / (d : ℝ)) *
            (c ^ (1 / (d : ℝ)) * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ))) =
            (w - w ^ 2) * c - w ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)) := fun w => by
          calc c ^ (((d : ℝ) - 1) / (d : ℝ)) *
                (c ^ (1 / (d : ℝ)) * (w - w ^ 2) - w ^ (1 - 2 / (d : ℝ)))
              = (w - w ^ 2) * (c ^ (((d : ℝ) - 1) / (d : ℝ)) * c ^ (1 / (d : ℝ))) -
                w ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)) := by ring
            _ = _ := by rw [hc_eq]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (halg w).symm⟩
        · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, halg w⟩
      rw [h1]
      apply le_antisymm
      · refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        refine (le_max_right 0 _).trans (le_csSup ?_ ⟨w, hw, rfl⟩)
        refine ⟨c / 4, ?_⟩
        rintro _ ⟨w', ⟨hw0, _⟩, rfl⟩
        refine max_le (by linarith) ?_
        have hq2 : w' - w' ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (w' - 1 / 2)]
        have hwp : 0 ≤ w' ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)) := by positivity
        nlinarith
      · refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        refine max_le ?_ ?_
        · rw [← h1]; exact mul_nonneg hnonneg (psiD_nonneg hd _)
        · refine le_csSup ?_ ⟨w, hw, rfl⟩
          refine ⟨c / 4, ?_⟩
          rintro _ ⟨w', ⟨hw0, _⟩, rfl⟩
          have hq2 : w' - w' ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (w' - 1 / 2)]
          have hwp : 0 ≤ w' ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)) := by positivity
          nlinarith
  have hDens : IsEnergyDensity (energyPsiD d) := by
    refine ⟨⟨convex_Ici 0, fun c₁ hc₁ c₂ hc₂ a b ha hb hab => ?_⟩, by simp [energyPsiD], ?_⟩
    · have hc₁' : (0 : ℝ) ≤ c₁ := hc₁
      have hc₂' : (0 : ℝ) ≤ c₂ := hc₂
      have hcm : 0 ≤ a * c₁ + b * c₂ := by nlinarith
      simp only [smul_eq_mul]
      rw [hE_eq_sSup (a * c₁ + b * c₂) hcm]
      refine csSup_le ⟨_, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
      rintro _ ⟨w, hw, rfl⟩
      have hconc : ConcaveOn ℝ (Ici (0 : ℝ)) (fun c : ℝ => c ^ (((d : ℝ) - 1) / (d : ℝ))) :=
        Real.concaveOn_rpow hdm1_pos.le hdm1_lt1.le
      have hwp : 0 ≤ w ^ (1 - 2 / (d : ℝ)) := Real.rpow_nonneg hw.1.le _
      have hbdd_c : ∀ c : ℝ, 0 ≤ c → BddAbove ((fun w' : ℝ => max 0 ((w' - w' ^ 2) * c -
          w' ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)))) '' Ioo 0 1) := by
        intro c hc
        refine ⟨c / 4, ?_⟩
        rintro _ ⟨w', ⟨hw0, _⟩, rfl⟩
        refine max_le (by linarith) ?_
        have hq2 : w' - w' ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (w' - 1 / 2)]
        have : 0 ≤ w' ^ (1 - 2 / (d : ℝ)) * c ^ (((d : ℝ) - 1) / (d : ℝ)) := by positivity
        nlinarith
      have hle1 : max 0 ((w - w ^ 2) * c₁ - w ^ (1 - 2 / (d : ℝ)) * c₁ ^ (((d : ℝ) - 1) / (d : ℝ))) ≤
          energyPsiD d c₁ := by rw [hE_eq_sSup c₁ hc₁']; exact le_csSup (hbdd_c c₁ hc₁') ⟨w, hw, rfl⟩
      have hle2 : max 0 ((w - w ^ 2) * c₂ - w ^ (1 - 2 / (d : ℝ)) * c₂ ^ (((d : ℝ) - 1) / (d : ℝ))) ≤
          energyPsiD d c₂ := by rw [hE_eq_sSup c₂ hc₂']; exact le_csSup (hbdd_c c₂ hc₂') ⟨w, hw, rfl⟩
      have hE_nn : ∀ c : ℝ, 0 ≤ c → 0 ≤ energyPsiD d c := by
        intro c hc
        rcases hc.eq_or_lt with rfl | hc'
        · simp [energyPsiD]
        · simp only [energyPsiD, not_le.2 hc', ↓reduceIte]
          exact mul_nonneg (Real.rpow_nonneg hc'.le _) (psiD_nonneg hd _)
      refine max_le (by nlinarith [hE_nn c₁ hc₁', hE_nn c₂ hc₂']) ?_
      have hconc_pt := hconc.2 hc₁ hc₂ ha hb hab
      simp only [smul_eq_mul] at hconc_pt
      have h1 : (w - w ^ 2) * c₁ - w ^ (1 - 2 / (d : ℝ)) * c₁ ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
          energyPsiD d c₁ := (le_max_right 0 _).trans hle1
      have h2 : (w - w ^ 2) * c₂ - w ^ (1 - 2 / (d : ℝ)) * c₂ ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
          energyPsiD d c₂ := (le_max_right 0 _).trans hle2
      have h3 := mul_le_mul_of_nonneg_left hconc_pt hwp
      nlinarith
    · rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨4 * ε, by linarith, fun c hc hdist => ?_⟩
      have hc0 : (0 : ℝ) ≤ c := hc
      simp only [energyPsiD, le_refl, ↓reduceIte, Real.dist_eq, sub_zero] at hdist ⊢
      rw [abs_of_nonneg hc0] at hdist
      rcases hc0.eq_or_lt with rfl | hc'
      · simp [hε]
      · simp only [not_le.2 hc', ↓reduceIte]
        have hnn : 0 ≤ c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ))) :=
          mul_nonneg (Real.rpow_nonneg hc'.le _) (psiD_nonneg hd _)
        rw [abs_of_nonneg hnn]
        have hup : c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ))) ≤ c / 4 := by
          have hp := psiD_le_quarter d (Real.rpow_nonneg hc'.le (1 / (d : ℝ)))
          calc c ^ (((d : ℝ) - 1) / (d : ℝ)) * psiD d (c ^ (1 / (d : ℝ)))
              ≤ c ^ (((d : ℝ) - 1) / (d : ℝ)) * (c ^ (1 / (d : ℝ)) / 4) := by gcongr
            _ = (c ^ (((d : ℝ) - 1) / (d : ℝ)) * c ^ (1 / (d : ℝ))) / 4 := by ring
            _ = c / 4 := by
                rw [← Real.rpow_add hc',
                  show ((d : ℝ) - 1) / (d : ℝ) + 1 / (d : ℝ) = 1 by field_simp; ring, Real.rpow_one]
        linarith
  refine ⟨hDens, ⟨⟨(convex_Ioi 0).prod (convex_Ioi 0), fun p₁ hp₁ p₂ hp₂ a b ha hb hab => ?_⟩, ?_⟩⟩
  · rcases p₁ with ⟨ρ₁, γ₁⟩; rcases p₂ with ⟨ρ₂, γ₂⟩
    have hρm : 0 < a * ρ₁ + b * ρ₂ := convex_comb_pos hp₁.1 hp₂.1 ha hb hab
    have hγm : 0 < a * γ₁ + b * γ₂ := convex_comb_pos hp₁.2 hp₂.2 ha hb hab
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    rw [Nfun_energyPsiD_eq_sSup hd (a * ρ₁ + b * ρ₂) hρm (a * γ₁ + b * γ₂) hγm,
      Nfun_energyPsiD_eq_sSup hd ρ₁ hp₁.1 γ₁ hp₁.2, Nfun_energyPsiD_eq_sSup hd ρ₂ hp₂.1 γ₂ hp₂.2]
    refine csSup_le ⟨_, (1 : ℝ), mem_Ioi.2 one_pos, rfl⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hbdd_p : ∀ ρ > 0, ∀ γ > 0,
        BddAbove ((fun z' : ℝ => z' * γ - z' ^ 2 - ρ * z' ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
      intro ρ hρ γ hγ
      refine ⟨γ ^ 2 / 4, ?_⟩
      rintro _ ⟨z', hz', rfl⟩
      have hz'' : (0 : ℝ) < z' := hz'
      have : 0 ≤ ρ * z' ^ (1 - 2 / (d : ℝ)) := mul_nonneg hρ.le (Real.rpow_nonneg hz''.le _)
      nlinarith [sq_nonneg (z' - γ / 2)]
    have h1 := le_csSup (hbdd_p ρ₁ hp₁.1 γ₁ hp₁.2) ⟨z, hz, rfl⟩
    have h2 := le_csSup (hbdd_p ρ₂ hp₂.1 γ₂ hp₂.2) ⟨z, hz, rfl⟩
    calc z * (a * γ₁ + b * γ₂) - z ^ 2 - (a * ρ₁ + b * ρ₂) * z ^ (1 - 2 / (d : ℝ))
        = a * (z * γ₁ - z ^ 2 - ρ₁ * z ^ (1 - 2 / (d : ℝ))) +
          b * (z * γ₂ - z ^ 2 - ρ₂ * z ^ (1 - 2 / (d : ℝ))) := by
            linear_combination (z ^ 2) * hab
      _ ≤ _ := by nlinarith
  · intro γ hγ ρ₁ hρ₁ ρ₂ hρ₂ hle
    have hρ₁' : (0 : ℝ) < ρ₁ := hρ₁
    have hρ₂' : (0 : ℝ) < ρ₂ := hρ₂
    have hanti : Nfun d 0 (energyPsiD d) (ρ₂, γ) ≤ Nfun d 0 (energyPsiD d) (ρ₁, γ) := by
      rw [Nfun_energyPsiD_eq_sSup hd ρ₂ hρ₂' γ hγ, Nfun_energyPsiD_eq_sSup hd ρ₁ hρ₁' γ hγ]
      refine csSup_le ⟨_, (1 : ℝ), mem_Ioi.2 one_pos, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      have hz' : (0 : ℝ) < z := hz
      have hbdd1 : BddAbove ((fun z' : ℝ => z' * γ - z' ^ 2 - ρ₁ * z' ^ (1 - 2 / (d : ℝ))) '' Ioi 0) := by
        refine ⟨γ ^ 2 / 4, ?_⟩
        rintro _ ⟨z', hz', rfl⟩
        have hz'' : (0 : ℝ) < z' := hz'
        have : 0 ≤ ρ₁ * z' ^ (1 - 2 / (d : ℝ)) := mul_nonneg hρ₁'.le (Real.rpow_nonneg hz''.le _)
        nlinarith [sq_nonneg (z' - γ / 2)]
      have hstep : z * γ - z ^ 2 - ρ₂ * z ^ (1 - 2 / (d : ℝ)) ≤
          z * γ - z ^ 2 - ρ₁ * z ^ (1 - 2 / (d : ℝ)) := by
        have : 0 ≤ z ^ (1 - 2 / (d : ℝ)) := Real.rpow_nonneg hz'.le _
        nlinarith
      exact hstep.trans (le_csSup hbdd1 ⟨z, hz, rfl⟩)
    exact mul_le_mul_of_nonneg_left hanti (by linarith)


end EVIPaper.Sec4.HighDimension
