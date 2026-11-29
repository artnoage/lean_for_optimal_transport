module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Sec4.HighDimension.ExtremeRay
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic

/-!
# Additive extremality of the universal energy in dimensions at least three

Weighted AM–GM gives an affine restriction of the transformed energy to a ray in the positive
quadrant. Both summands of an admissible decomposition restrict to affine functions on that ray.
Its associated densities cover the positive part of the energy; the two summands also vanish on
the zero set. This proves Theorem B.4(a)(6), including at density zero.

Proof by antigravity. Canonical integration by codex.
-/

@[expose] public section

namespace EVIPaper.Sec4.HighDimension

open Set EVIPaper.Sec2 EVIPaper.Sec4

/-- Weighted AM–GM inequality behind the exact affine ray of `Nfun d 0 (energyPsiD d)`:
for `d ≥ 3` and every `z > 0`, `((d + 2) / 2) * z ≤ z ^ 2 + (d / 2) * z ^ (1 - 2 / d)`. -/
private lemma psiD_ray_amgm {d : ℕ} (hd : 3 ≤ d) {z : ℝ} (hz : 0 < z) :
    ((d : ℝ) + 2) / 2 * z ≤ z ^ 2 + (d : ℝ) / 2 * z ^ (1 - 2 / (d : ℝ)) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have hw1 : (0 : ℝ) ≤ 2 / ((d : ℝ) + 2) := by positivity
  have hw2 : (0 : ℝ) ≤ (d : ℝ) / ((d : ℝ) + 2) := by positivity
  have hwsum : 2 / ((d : ℝ) + 2) + (d : ℝ) / ((d : ℝ) + 2) = 1 := by
    field_simp [hd2.ne']
    ring
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (sq_nonneg z) (Real.rpow_nonneg hz.le (1 - 2 / (d : ℝ))) hwsum
  have hgeom : (z ^ 2) ^ (2 / ((d : ℝ) + 2)) *
      (z ^ (1 - 2 / (d : ℝ))) ^ ((d : ℝ) / ((d : ℝ) + 2)) = z := by
    rw [← Real.rpow_natCast z 2, Nat.cast_ofNat,
      ← Real.rpow_mul hz.le, ← Real.rpow_mul hz.le, ← Real.rpow_add hz]
    have hexp : 2 * (2 / ((d : ℝ) + 2)) + (1 - 2 / (d : ℝ)) * ((d : ℝ) / ((d : ℝ) + 2)) = 1 := by
      field_simp [hd0.ne', hd2.ne']
      ring
    rw [hexp, Real.rpow_one]
  rw [hgeom] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm (show (0 : ℝ) ≤ ((d : ℝ) + 2) / 2 by positivity)
  have hrhs : ((d : ℝ) + 2) / 2 *
      (2 / ((d : ℝ) + 2) * z ^ 2 + (d : ℝ) / ((d : ℝ) + 2) * z ^ (1 - 2 / (d : ℝ))) =
      z ^ 2 + (d : ℝ) / 2 * z ^ (1 - 2 / (d : ℝ)) := by
    field_simp [hd2.ne']
  linarith

/-- Exact evaluation of `Nfun d 0 (energyPsiD d)` along the affine ray
`α ↦ ((d / 2) * α, 2 + ((d - 2) / 2) * α)` for `α ∈ (0, 1]`. -/
theorem Nfun_energyPsiD_ray {d : ℕ} (hd : 3 ≤ d) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Nfun d 0 (energyPsiD d) ((d : ℝ) / 2 * α, 2 + ((d : ℝ) - 2) / 2 * α) = 1 - α := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  set ρ : ℝ := (d : ℝ) / 2 * α
  set γ : ℝ := 2 + ((d : ℝ) - 2) / 2 * α
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hγ_gt2 : 2 < γ := by dsimp [γ]; nlinarith
  have hγ : 0 < γ := by linarith
  have hbound : ∀ z : ℝ, 0 < z → z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ)) ≤ 1 - α := by
    intro z hz
    have h1 : 2 * z - z ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z - 1)]
    have h2 : ((d : ℝ) + 2) / 2 * z - z ^ 2 - (d : ℝ) / 2 * z ^ (1 - 2 / (d : ℝ)) ≤ 0 := by
      linarith [psiD_ray_amgm hd hz]
    have halg : z * γ - z ^ 2 - ρ * z ^ (1 - 2 / (d : ℝ)) =
        (1 - α) * (2 * z - z ^ 2) +
          α * (((d : ℝ) + 2) / 2 * z - z ^ 2 - (d : ℝ) / 2 * z ^ (1 - 2 / (d : ℝ))) := by
      dsimp [ρ, γ]; ring
    rw [halg]
    nlinarith
  change Nfun d 0 (energyPsiD d) (ρ, γ) = 1 - α
  rw [Nfun_energyPsiD_eq_sSup hd ρ hρ γ hγ]
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, one_pow, Real.one_rpow, mul_one]
    dsimp [ρ, γ]
    ring
  · rintro _ ⟨z, hz, rfl⟩
    exact hbound z hz

/-- Endpoint identity: at `α = 1`, the ray density `γ(1)^(d+2) / ρ(1)^d` equals `xd d ^ d`. -/
private lemma ray_density_at_one {d : ℕ} (hd : 3 ≤ d) :
    (2 + ((d : ℝ) - 2) / 2 * 1) ^ (d + 2) / ((d : ℝ) / 2 * 1) ^ d = xd d ^ d := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  have hd2 : (0 : ℝ) < ((d : ℝ) + 2) / 2 := by positivity
  have h1 : 2 + ((d : ℝ) - 2) / 2 * 1 = ((d : ℝ) + 2) / 2 := by ring
  have h2 : (d : ℝ) / 2 * 1 = (d : ℝ) / 2 := by ring
  rw [h1, h2, xd, mul_pow, ← Real.rpow_natCast ((((d : ℝ) + 2) / 2) ^ (2 / (d : ℝ))) d,
    ← Real.rpow_mul hd2.le, div_mul_cancel₀ _ hd0.ne', Real.rpow_two, pow_add]
  have hdiv : (((d : ℝ) + 2) / 2) ^ d / ((d : ℝ) / 2) ^ d = (((d : ℝ) + 2) / (d : ℝ)) ^ d := by
    rw [← div_pow]
    congr 1
    field_simp [hd0.ne']
  rw [mul_div_right_comm, hdiv]

/-- Every `c > xd d ^ d` is attained along the ray `α ↦ γ(α)^(d+2) / ρ(α)^d` for some `α ∈ (0, 1)`. -/
private lemma exists_ray_param_of_gt {d : ℕ} (hd : 3 ≤ d) {c : ℝ} (hc : xd d ^ d < c) :
    ∃ α ∈ Ioo (0 : ℝ) 1,
      (2 + ((d : ℝ) - 2) / 2 * α) ^ (d + 2) / ((d : ℝ) / 2 * α) ^ d = c := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  let C : ℝ → ℝ := fun α ↦ (2 + ((d : ℝ) - 2) / 2 * α) ^ (d + 2) / ((d : ℝ) / 2 * α) ^ d
  have hC1 : C 1 = xd d ^ d := ray_density_at_one hd
  have hc_pos : 0 < c := (pow_pos (xd_pos hd) d).trans hc
  set α₀ : ℝ := min (1 / 2 : ℝ) (2 ^ (d + 2) / (((d : ℝ) / 2) ^ d * (c + 1)))
  have hα₀_pos : 0 < α₀ := by
    dsimp [α₀]
    exact lt_min (by norm_num) (by positivity)
  have hα₀_lt1 : α₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hCα₀ : c ≤ C α₀ := by
    have hγ_ge : (2 : ℝ) ≤ 2 + ((d : ℝ) - 2) / 2 * α₀ := by nlinarith
    have hnum : (2 : ℝ) ^ (d + 2) ≤ (2 + ((d : ℝ) - 2) / 2 * α₀) ^ (d + 2) :=
      pow_le_pow_left₀ (by norm_num) hγ_ge _
    have hα_pow : α₀ ^ d ≤ α₀ := by
      have hle1 : α₀ ≤ 1 := hα₀_lt1.le
      calc α₀ ^ d = α₀ ^ (d - 1) * α₀ := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        _ ≤ 1 * α₀ := mul_le_mul_of_nonneg_right (pow_le_one₀ hα₀_pos.le hle1) hα₀_pos.le
        _ = α₀ := one_mul _
    have hden_pos : 0 < ((d : ℝ) / 2 * α₀) ^ d := by positivity
    have hden_le : ((d : ℝ) / 2 * α₀) ^ d ≤ ((d : ℝ) / 2) ^ d * α₀ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hα_pow (by positivity)
    have hα_le : α₀ ≤ 2 ^ (d + 2) / (((d : ℝ) / 2) ^ d * (c + 1)) := min_le_right _ _
    have hden_le2 : ((d : ℝ) / 2) ^ d * α₀ ≤ 2 ^ (d + 2) / (c + 1) := by
      have h1 := mul_le_mul_of_nonneg_left hα_le (show (0 : ℝ) ≤ ((d : ℝ) / 2) ^ d by positivity)
      have h2 : ((d : ℝ) / 2) ^ d * (2 ^ (d + 2) / (((d : ℝ) / 2) ^ d * (c + 1))) =
          2 ^ (d + 2) / (c + 1) := by
        have hdp : ((d : ℝ) / 2) ^ d ≠ 0 := by positivity
        field_simp [hdp]
      linarith
    have hc1 : c + 1 ≤ C α₀ := by
      dsimp [C]
      rw [le_div_iff₀ hden_pos]
      have h3 : (c + 1) * ((d : ℝ) / 2 * α₀) ^ d ≤ (c + 1) * (2 ^ (d + 2) / (c + 1)) :=
        mul_le_mul_of_nonneg_left (hden_le.trans hden_le2) (by linarith)
      rw [mul_div_cancel₀ _ (by linarith : c + 1 ≠ 0)] at h3
      exact h3.trans hnum
    linarith
  have hC_cont : ContinuousOn C (Icc α₀ 1) := by
    refine ContinuousOn.div ?_ ?_ fun α hα ↦ ?_
    · exact ((continuous_const.add (continuous_const.mul continuous_id)).pow _).continuousOn
    · exact ((continuous_const.mul continuous_id).pow _).continuousOn
    · have hα_pos : 0 < α := lt_of_lt_of_le hα₀_pos hα.1
      positivity
  have hmem : c ∈ Icc (C 1) (C α₀) := ⟨hC1.symm ▸ hc.le, hCα₀⟩
  obtain ⟨α, hα_Icc, hCα⟩ := intermediate_value_Icc' hα₀_lt1.le hC_cont hmem
  refine ⟨α, ⟨lt_of_lt_of_le hα₀_pos hα_Icc.1, lt_of_le_of_ne hα_Icc.2 fun h1 ↦ ?_⟩, hCα⟩
  rw [h1, hC1] at hCα
  linarith

/-- **Additive extreme-ray property of `energyPsiD` in `d ≥ 3` (convex-`Nfun` form):**
if `E₁, E₂` vanish at `0`, have convex `Nfun d 0 E_i` on `positiveQuadrant`, and sum to
`energyPsiD d` on `[0, ∞)`, then each `E_i` is a nonnegative scalar multiple of `energyPsiD d`
on `[0, ∞)`, with the two scalars summing to `1`. -/
theorem energyPsiD_additive_extreme_ray_of_convexOn {d : ℕ} (hd : 3 ≤ d)
    {E₁ E₂ : ℝ → ℝ} (h0₁ : E₁ 0 = 0) (h0₂ : E₂ 0 = 0)
    (hconv₁ : ConvexOn ℝ positiveQuadrant (Nfun d 0 E₁))
    (hconv₂ : ConvexOn ℝ positiveQuadrant (Nfun d 0 E₂))
    (hsum : ∀ c ≥ 0, E₁ c + E₂ c = energyPsiD d c) :
    ∃ θ₁ θ₂ : ℝ, 0 ≤ θ₁ ∧ 0 ≤ θ₂ ∧ θ₁ + θ₂ = 1 ∧
      (∀ c ≥ 0, E₁ c = θ₁ * energyPsiD d c) ∧
      (∀ c ≥ 0, E₂ c = θ₂ * energyPsiD d c) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by positivity
  -- Nonnegativity of E₁, E₂ on [0, ∞) from Theorem B.1 (`energy_ge_half_lam_ge_three`).
  have energy_nonneg {E : ℝ → ℝ} (h0 : E 0 = 0)
      (hconv : ConvexOn ℝ positiveQuadrant (Nfun d 0 E)) (c : ℝ) (hc : 0 ≤ c) :
      0 ≤ E c := by
    rcases hc.eq_or_lt with rfl | hc'
    · rw [h0]
    · simpa using energy_ge_half_lam_ge_three hd hconv hc'
  -- Ray restrictions f_i(α) := Nfun d 0 E_i (ρ α, γ α) on (0, 1].
  let ρ : ℝ → ℝ := fun α ↦ (d : ℝ) / 2 * α
  let γ : ℝ → ℝ := fun α ↦ 2 + ((d : ℝ) - 2) / 2 * α
  let f₁ : ℝ → ℝ := fun α ↦ Nfun d 0 E₁ (ρ α, γ α)
  let f₂ : ℝ → ℝ := fun α ↦ Nfun d 0 E₂ (ρ α, γ α)
  have hray_pos : ∀ α ∈ Ioc (0 : ℝ) 1, (ρ α, γ α) ∈ positiveQuadrant := by
    intro α hα
    have hα0 : 0 < α := hα.1
    exact ⟨show (0 : ℝ) < (d : ℝ) / 2 * α by positivity,
      show (0 : ℝ) < 2 + ((d : ℝ) - 2) / 2 * α by nlinarith⟩
  have hf_sum : ∀ α ∈ Ioc (0 : ℝ) 1, f₁ α + f₂ α = 1 - α := by
    intro α hα
    have hρ : 0 < ρ α := (hray_pos α hα).1
    have hγ : 0 < γ α := (hray_pos α hα).2
    have hc : 0 < γ α ^ (d + 2) / ρ α ^ d := by positivity
    have hadd : f₁ α + f₂ α = Nfun d 0 (energyPsiD d) (ρ α, γ α) := by
      dsimp only [f₁, f₂, Nfun]
      rw [← hsum _ hc.le]
      ring
    rw [hadd]
    exact Nfun_energyPsiD_ray hd hα.1 hα.2
  have hf_nn₁ : ∀ α ∈ Ioc (0 : ℝ) 1, 0 ≤ f₁ α := fun α hα ↦
    Nfun_nonneg_of_convexOn_ge_three hd hconv₁ (hray_pos α hα).1 (hray_pos α hα).2
  have hf_nn₂ : ∀ α ∈ Ioc (0 : ℝ) 1, 0 ≤ f₂ α := fun α hα ↦
    Nfun_nonneg_of_convexOn_ge_three hd hconv₂ (hray_pos α hα).1 (hray_pos α hα).2
  have ray_convex {E : ℝ → ℝ} (hconv : ConvexOn ℝ positiveQuadrant (Nfun d 0 E)) :
      ConvexOn ℝ (Ioc 0 1) (fun α ↦ Nfun d 0 E (ρ α, γ α)) := by
    refine ⟨convex_Ioc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hcomb : (ρ (a * x + b * y), γ (a * x + b * y)) =
        a • (ρ x, γ x) + b • (ρ y, γ y) := by
      ext <;> dsimp [ρ, γ]
      · ring
      · linear_combination 2 * hab.symm
    change Nfun d 0 E (ρ (a * x + b * y), γ (a * x + b * y)) ≤ _
    rw [hcomb]
    exact hconv.2 (hray_pos x hx) (hray_pos y hy) ha hb hab
  have hf_conv₁ : ConvexOn ℝ (Ioc 0 1) f₁ := ray_convex hconv₁
  have hf_conv₂ : ConvexOn ℝ (Ioc 0 1) f₂ := ray_convex hconv₂
  -- At α = 1: f₁(1) = f₂(1) = 0.
  have h1_mem : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
  have hf₁_1 : f₁ 1 = 0 := by linarith [hf_sum 1 h1_mem, hf_nn₁ 1 h1_mem, hf_nn₂ 1 h1_mem]
  have hf₂_1 : f₂ 1 = 0 := by linarith [hf_sum 1 h1_mem, hf_nn₁ 1 h1_mem, hf_nn₂ 1 h1_mem]
  -- Exact affinity of f₁, f₂ on (0, 1]: for any 0 < α₀ ≤ α ≤ 1, f_i(α) = ((1 - α)/(1 - α₀)) * f_i(α₀).
  have hratio : ∀ α₀ α : ℝ, 0 < α₀ → α₀ ≤ α → α ≤ 1 → α₀ < 1 →
      f₁ α = (1 - α) / (1 - α₀) * f₁ α₀ ∧ f₂ α = (1 - α) / (1 - α₀) * f₂ α₀ := by
    intro α₀ α hα₀ hle hα1 hα₀1
    have hd_pos : 0 < 1 - α₀ := sub_pos.mpr hα₀1
    set t : ℝ := (1 - α) / (1 - α₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hα1) hd_pos.le
    have ht1 : t ≤ 1 := (div_le_one hd_pos).mpr (by linarith)
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcomb : t * α₀ + (1 - t) * 1 = α := by
      dsimp [t]; field_simp [hd_pos.ne']; ring
    have hle₁ : f₁ α ≤ t * f₁ α₀ := by
      have h := hf_conv₁.2 ⟨hα₀, hα₀1.le⟩ h1_mem ht0 h1mt (add_sub_cancel t 1)
      simp only [smul_eq_mul] at h
      rw [hcomb, hf₁_1, mul_zero, add_zero] at h
      exact h
    have hle₂ : f₂ α ≤ t * f₂ α₀ := by
      have h := hf_conv₂.2 ⟨hα₀, hα₀1.le⟩ h1_mem ht0 h1mt (add_sub_cancel t 1)
      simp only [smul_eq_mul] at h
      rw [hcomb, hf₂_1, mul_zero, add_zero] at h
      exact h
    have hsum_eq : t * f₁ α₀ + t * f₂ α₀ = 1 - α := by
      rw [← mul_add, hf_sum α₀ ⟨hα₀, hα₀1.le⟩]
      dsimp [t]; field_simp [hd_pos.ne']
    have hsum_α : f₁ α + f₂ α = 1 - α := hf_sum α ⟨lt_of_lt_of_le hα₀ hle, hα1⟩
    exact ⟨by linarith, by linarith⟩
  -- Define θ_i := 2 * f_i(1/2) and prove f_i(α) = θ_i * (1 - α) for all α ∈ (0, 1].
  set θ₁ : ℝ := 2 * f₁ (1 / 2)
  set θ₂ : ℝ := 2 * f₂ (1 / 2)
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hθ₁_nn : 0 ≤ θ₁ := mul_nonneg (by norm_num) (hf_nn₁ _ hhalf_mem)
  have hθ₂_nn : 0 ≤ θ₂ := mul_nonneg (by norm_num) (hf_nn₂ _ hhalf_mem)
  have hθ_sum : θ₁ + θ₂ = 1 := by
    have hs := hf_sum (1 / 2) hhalf_mem
    dsimp [θ₁, θ₂]; linarith
  have hf_eq : ∀ α ∈ Ioc (0 : ℝ) 1, f₁ α = θ₁ * (1 - α) ∧ f₂ α = θ₂ * (1 - α) := by
    intro α hα
    rcases le_or_gt α (1 / 2) with hle | hgt
    · obtain ⟨h1, h2⟩ := hratio α (1 / 2) hα.1 hle (by norm_num) (lt_of_le_of_lt hle (by norm_num))
      have hd_ne : 1 - α ≠ 0 := by linarith
      constructor
      · dsimp [θ₁]; rw [h1]; field_simp [hd_ne]; ring
      · dsimp [θ₂]; rw [h2]; field_simp [hd_ne]; ring
    · obtain ⟨h1, h2⟩ := hratio (1 / 2) α (by norm_num) hgt.le hα.2 (by norm_num)
      constructor
      · dsimp [θ₁]; rw [h1]; ring
      · dsimp [θ₂]; rw [h2]; ring
  -- Transfer back to E₁, E₂ on all of [0, ∞).
  have hboth (c : ℝ) (hc : 0 ≤ c) :
      E₁ c = θ₁ * energyPsiD d c ∧ E₂ c = θ₂ * energyPsiD d c := by
    rcases le_or_gt c (xd d ^ d) with hle | hgt
    · have hzero := energyPsiD_eq_zero_of_le hd hle
      rw [hzero, mul_zero, mul_zero]
      have hs := hsum c hc
      rw [hzero] at hs
      have h₁ := energy_nonneg h0₁ hconv₁ c hc
      have h₂ := energy_nonneg h0₂ hconv₂ c hc
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨α, hα, hCα⟩ := exists_ray_param_of_gt hd hgt
      have hα' : α ∈ Ioc (0 : ℝ) 1 := ⟨hα.1, hα.2.le⟩
      have hρ : 0 < (d : ℝ) / 2 * α := (hray_pos α hα').1
      have hγ : 0 < 2 + ((d : ℝ) - 2) / 2 * α := (hray_pos α hα').2
      have hfac : ((d : ℝ) / 2 * α / (2 + ((d : ℝ) - 2) / 2 * α)) ^ d ≠ 0 := by positivity
      obtain ⟨h₁, h₂⟩ := hf_eq α hα'
      rw [← Nfun_energyPsiD_ray hd hα.1 hα.2.le] at h₁ h₂
      dsimp only [f₁, f₂, ρ, γ, Nfun] at h₁ h₂
      simp only [zero_div, zero_mul, sub_zero, hCα] at h₁ h₂
      exact ⟨mul_left_cancel₀ hfac (by linarith), mul_left_cancel₀ hfac (by linarith)⟩
  exact ⟨θ₁, θ₂, hθ₁_nn, hθ₂_nn, hθ_sum, fun c hc ↦ (hboth c hc).1,
    fun c hc ↦ (hboth c hc).2⟩

/-- **A2 Theorem B.4(a)(6) (Additive extreme ray of `E_{Ψ_d}` in the `LMS₀` cone for `d ≥ 3`):**
if `E₁, E₂` are convex energy densities satisfying `LMSCondition d 0` whose sum on `[0, ∞)` equals
`energyPsiD d`, then each summand is a nonnegative scalar multiple of `energyPsiD d` on `[0, ∞)`. -/
theorem energyPsiD_additive_extreme_ray {d : ℕ} (hd : 3 ≤ d)
    {E₁ E₂ : ℝ → ℝ} (hE₁ : IsEnergyDensity E₁) (hE₂ : IsEnergyDensity E₂)
    (hLMS₁ : LMSCondition d 0 E₁) (hLMS₂ : LMSCondition d 0 E₂)
    (hsum : ∀ c ≥ 0, E₁ c + E₂ c = energyPsiD d c) :
    ∃ θ₁ θ₂ : ℝ, 0 ≤ θ₁ ∧ 0 ≤ θ₂ ∧ θ₁ + θ₂ = 1 ∧
      (∀ c ≥ 0, E₁ c = θ₁ * energyPsiD d c) ∧
      (∀ c ≥ 0, E₂ c = θ₂ * energyPsiD d c) :=
  energyPsiD_additive_extreme_ray_of_convexOn hd hE₁.map_zero hE₂.map_zero hLMS₁.1 hLMS₂.1 hsum

end EVIPaper.Sec4.HighDimension
