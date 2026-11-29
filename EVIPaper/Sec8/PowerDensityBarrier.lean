module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! The scalar comparison for D2–D3 (3.7). Its damped positive barrier starts above
the equilibrium and yields a bound independent of the initial density cap at positive times.
Proof of the barrier by antigravity. Canonical integration and limit lemmas by codex. -/

@[expose] public section

namespace EVIPaper.Sec8

open Filter Set Topology

/-- The instant `L^∞` regularisation envelope `B` in D2–D3 Theorem 3.3 (3.7). -/
noncomputable def shkPowerInstantBound (A P c₀ t : ℝ) : ℝ :=
  (c₀ / (A * (1 - Real.exp (-4 * P * (P - 1) * c₀ * t)))) ^ (1 / (P - 1))

private theorem rpow_neg_inv_sq {y q : ℝ} (hy : 0 < y) (hq : 0 < q) :
    (y ^ (-1 / (2 * q))) ^ 2 = y ^ (-1 / q) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
  congr 1
  push_cast
  field_simp [hq.ne']

private theorem rpow_neg_inv_rpow {y q : ℝ} (hy : 0 < y) (hq : 0 < q) :
    (y ^ (-1 / q)) ^ q = y⁻¹ := by
  rw [← Real.rpow_mul hy.le]
  have heq : -1 / q * q = (-1 : ℝ) := by field_simp [hq.ne']
  rw [heq, Real.rpow_neg_one]

private theorem rpow_neg_inv_sub_one {y q : ℝ} (hy : 0 < y) :
    y ^ (-1 / (2 * q) - 1) = y ^ (-1 / (2 * q)) / y := by
  rw [Real.rpow_sub hy, Real.rpow_one]

private noncomputable def dampedY (A P c₀ K lam s : ℝ) : ℝ :=
  (A - K * Real.exp (-4 * lam * P * (P - 1) * c₀ * s)) / c₀

private noncomputable def dampedR (A P c₀ K lam s : ℝ) : ℝ :=
  (dampedY A P c₀ K lam s) ^ (-1 / (2 * (P - 1)))

private theorem dampedY_ge {A P c₀ K lam s : ℝ}
    (hP : 1 < P) (hc₀ : 0 < c₀) (hK : 0 < K) (hlam : 0 ≤ lam) (hs : 0 ≤ s) :
    (A - K) / c₀ ≤ dampedY A P c₀ K lam s := by
  have hq : 0 < P - 1 := sub_pos.mpr hP
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hexp_le : Real.exp (-4 * lam * P * (P - 1) * c₀ * s) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hnn : 0 ≤ 4 * lam * P * (P - 1) * c₀ * s := by positivity
    linarith only [hnn]
  dsimp [dampedY]
  rw [div_le_div_iff_of_pos_right hc₀]
  have hmul := mul_le_mul_of_nonneg_left hexp_le hK.le
  linarith only [hmul]

private theorem dampedY_mono {A P c₀ K lam s₁ s₂ : ℝ}
    (hP : 1 < P) (hc₀ : 0 < c₀) (hK : 0 < K) (hlam : 0 ≤ lam) (hs12 : s₁ ≤ s₂) :
    dampedY A P c₀ K lam s₁ ≤ dampedY A P c₀ K lam s₂ := by
  have hq : 0 < P - 1 := sub_pos.mpr hP
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hcoef : 0 ≤ 4 * lam * P * (P - 1) * c₀ := by positivity
  have hexp : Real.exp (-4 * lam * P * (P - 1) * c₀ * s₂) ≤
      Real.exp (-4 * lam * P * (P - 1) * c₀ * s₁) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hs12 hcoef
    linarith only [hmul]
  dsimp [dampedY]
  rw [div_le_div_iff_of_pos_right hc₀]
  have hmul := mul_le_mul_of_nonneg_left hexp hK.le
  linarith only [hmul]

private theorem damped_diff_eq {A P c₀ K lam s : ℝ}
    (hP : 1 < P) (hc₀ : 0 < c₀) (hy : 0 < dampedY A P c₀ K lam s) :
    A * P * (dampedR A P c₀ K lam s ^ 2) ^ (P - 1) - P * c₀ =
      P * K * Real.exp (-4 * lam * P * (P - 1) * c₀ * s) / dampedY A P c₀ K lam s := by
  have hq : 0 < P - 1 := sub_pos.mpr hP
  rw [dampedR, rpow_neg_inv_sq hy hq, rpow_neg_inv_rpow hy hq]
  have hcy : A - c₀ * dampedY A P c₀ K lam s =
      K * Real.exp (-4 * lam * P * (P - 1) * c₀ * s) := by
    dsimp [dampedY]
    rw [mul_div_cancel₀ _ hc₀.ne']
    ring
  calc
    A * P * (dampedY A P c₀ K lam s)⁻¹ - P * c₀
      = P * (A - c₀ * dampedY A P c₀ K lam s) / dampedY A P c₀ K lam s := by
        field_simp [hy.ne']
    _ = P * K * Real.exp (-4 * lam * P * (P - 1) * c₀ * s) / dampedY A P c₀ K lam s := by
        rw [hcy]
        ring

/-- Single-step discrete recurrence for the closed-form damped ODE barrier `dampedR`,
uniformly over every `s ≥ 0` once `M * h ≤ -Real.log lam`. -/
private theorem dampedR_step_le {A P c₀ v₀ K lam h s : ℝ}
    (hP : 1 < P) (hA : 0 < A) (hc₀ : 0 < c₀) (hv₀ : 0 < v₀)
    (hK_def : K = A - c₀ * v₀ ^ (-(P - 1))) (hK : 0 < K) (hKA : K < A)
    (hlam0 : 0 < lam) (hh : 0 < h) (hs : 0 ≤ s)
    (hMh : ((1 + 1 / (2 * (P - 1))) * (4 * lam * P * (P - 1) * A * v₀ ^ (P - 1)) +
      4 * lam * P * (P - 1) * c₀) * h ≤ -Real.log lam) :
    dampedR A P c₀ K lam s ≤ dampedR A P c₀ K lam (s + h) *
      (1 + 2 * h * (A * P * (dampedR A P c₀ K lam (s + h) ^ 2) ^ (P - 1) - P * c₀)) := by
  let q : ℝ := P - 1
  have hq : 0 < q := sub_pos.mpr hP
  have hP0 : 0 < P := zero_lt_one.trans hP
  let α : ℝ := 1 + 1 / (2 * q)
  have hα : 0 < α := by positivity
  let M : ℝ := α * (4 * lam * P * q * A * v₀ ^ q) + 4 * lam * P * q * c₀
  have hAK_eq : (A - K) / c₀ = v₀ ^ (-q) := by
    rw [hK_def]
    simp only [sub_sub_cancel]
    have : c₀ * v₀ ^ (-(P - 1)) / c₀ = v₀ ^ (-(P - 1)) := mul_div_cancel_left₀ _ hc₀.ne'
    exact this
  have hv₀_inv : 0 < v₀ ^ (-q) := Real.rpow_pos_of_pos hv₀ (-q)
  have hy_ge : ∀ {x : ℝ}, 0 ≤ x → v₀ ^ (-q) ≤ dampedY A P c₀ K lam x := fun hx ↦ by
    rw [← hAK_eq]
    exact dampedY_ge hP hc₀ hK hlam0.le hx
  have hy_pos : ∀ {x : ℝ}, 0 ≤ x → 0 < dampedY A P c₀ K lam x := fun hx ↦
    hv₀_inv.trans_le (hy_ge hx)
  let g (x : ℝ) : ℝ := 2 * dampedR A P c₀ K lam x *
    (A * P * (dampedR A P c₀ K lam x ^ 2) ^ q - P * c₀)
  have hg_eq : ∀ {x : ℝ}, 0 ≤ x →
      g x = 2 * P * K * (dampedY A P c₀ K lam x) ^ (-α) *
        Real.exp (-4 * lam * P * q * c₀ * x) := by
    intro x hx
    have hyx := hy_pos hx
    dsimp [g]
    rw [damped_diff_eq hP hc₀ hyx]
    have hrpow : dampedR A P c₀ K lam x / dampedY A P c₀ K lam x =
        (dampedY A P c₀ K lam x) ^ (-α) := by
      dsimp [dampedR, α, q]
      rw [← rpow_neg_inv_sub_one hyx]
      congr 1
      ring
    calc
      2 * dampedR A P c₀ K lam x *
          (P * K * Real.exp (-4 * lam * P * q * c₀ * x) / dampedY A P c₀ K lam x)
        = 2 * P * K * (dampedR A P c₀ K lam x / dampedY A P c₀ K lam x) *
            Real.exp (-4 * lam * P * q * c₀ * x) := by ring
      _ = 2 * P * K * (dampedY A P c₀ K lam x) ^ (-α) *
            Real.exp (-4 * lam * P * q * c₀ * x) := by rw [hrpow]
  have hg_anti : ∀ {x₁ x₂ : ℝ}, 0 ≤ x₁ → x₁ ≤ x₂ → g x₂ ≤ g x₁ := by
    intro x₁ x₂ hx1 hx12
    have hx2 : 0 ≤ x₂ := hx1.trans hx12
    rw [hg_eq hx1, hg_eq hx2]
    have hy1 := hy_pos hx1
    have hy12 := dampedY_mono (A := A) (K := K) hP hc₀ hK hlam0.le hx12
    have hrpow_le : (dampedY A P c₀ K lam x₂) ^ (-α) ≤ (dampedY A P c₀ K lam x₁) ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hy1 hy12 (neg_nonpos.mpr hα.le)
    have hcoef : 0 ≤ 4 * lam * P * q * c₀ := by positivity
    have hexp_le : Real.exp (-4 * lam * P * q * c₀ * x₂) ≤
        Real.exp (-4 * lam * P * q * c₀ * x₁) := by
      rw [Real.exp_le_exp]
      have hmul := mul_le_mul_of_nonneg_left hx12 hcoef
      linarith only [hmul]
    have hPK : 0 ≤ 2 * P * K := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow_le hPK) hexp_le
      (Real.exp_pos _).le (mul_nonneg hPK (Real.rpow_nonneg hy1.le _))
  -- Global ratio bound `lam * g s ≤ g (s + h)`.
  have hg_ratio : lam * g s ≤ g (s + h) := by
    have hsh : 0 ≤ s + h := add_nonneg hs hh.le
    have hys := hy_pos hs
    have hysh := hy_pos hsh
    have hy_diff : dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s ≤
        4 * lam * P * q * A * h := by
      have hexp_diff : 1 - Real.exp (-4 * lam * P * q * c₀ * h) ≤ 4 * lam * P * q * c₀ * h := by
        have := Real.add_one_le_exp (-4 * lam * P * q * c₀ * h)
        linarith only [this]
      have hexp_s_le : Real.exp (-4 * lam * P * q * c₀ * s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hnn : 0 ≤ 4 * lam * P * q * c₀ * s := by positivity
        linarith only [hnn]
      have h0 : 0 ≤ 1 - Real.exp (-4 * lam * P * q * c₀ * h) := by
        have hle : Real.exp (-4 * lam * P * q * c₀ * h) ≤ 1 := by
          rw [Real.exp_le_one_iff]
          have hnn : 0 ≤ 4 * lam * P * q * c₀ * h := by positivity
          linarith only [hnn]
        linarith only [hle]
      have hfactor : dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s =
          (K / c₀) * Real.exp (-4 * lam * P * q * c₀ * s) *
            (1 - Real.exp (-4 * lam * P * q * c₀ * h)) := by
        dsimp [dampedY, q]
        have hexp_add : Real.exp (-4 * lam * P * (P - 1) * c₀ * (s + h)) =
            Real.exp (-4 * lam * P * (P - 1) * c₀ * s) *
              Real.exp (-4 * lam * P * (P - 1) * c₀ * h) := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [hexp_add]
        field_simp [hc₀.ne']
        ring
      rw [hfactor]
      have hKA' : K / c₀ * Real.exp (-4 * lam * P * q * c₀ * s) ≤ A / c₀ * 1 :=
        mul_le_mul (div_le_div_of_nonneg_right hKA.le hc₀.le) hexp_s_le
          (Real.exp_pos _).le (div_nonneg hA.le hc₀.le)
      calc
        (K / c₀) * Real.exp (-4 * lam * P * q * c₀ * s) *
            (1 - Real.exp (-4 * lam * P * q * c₀ * h))
          ≤ (A / c₀ * 1) * (4 * lam * P * q * c₀ * h) :=
            mul_le_mul hKA' hexp_diff h0 (by positivity)
        _ = 4 * lam * P * q * A * h := by field_simp [hc₀.ne']
    have hy_div_le : dampedY A P c₀ K lam (s + h) / dampedY A P c₀ K lam s ≤
        Real.exp (4 * lam * P * q * A * v₀ ^ q * h) := by
      have hinv_le : (dampedY A P c₀ K lam s)⁻¹ ≤ v₀ ^ q := by
        have h1 := inv_anti₀ hv₀_inv (hy_ge hs)
        rwa [← Real.rpow_neg hv₀.le, neg_neg] at h1
      have hnn : 0 ≤ dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s :=
        sub_nonneg.mpr (dampedY_mono hP hc₀ hK hlam0.le (le_add_of_nonneg_right hh.le))
      have h1 : (dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s) /
          dampedY A P c₀ K lam s ≤ 4 * lam * P * q * A * v₀ ^ q * h := by
        rw [div_eq_mul_inv]
        calc
          (dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s) * (dampedY A P c₀ K lam s)⁻¹
            ≤ (4 * lam * P * q * A * h) * v₀ ^ q :=
              mul_le_mul hy_diff hinv_le (inv_pos.mpr hys).le (by positivity)
          _ = 4 * lam * P * q * A * v₀ ^ q * h := by ring
      have h2 : dampedY A P c₀ K lam (s + h) / dampedY A P c₀ K lam s =
          1 + (dampedY A P c₀ K lam (s + h) - dampedY A P c₀ K lam s) / dampedY A P c₀ K lam s := by
        field_simp [hys.ne']
        ring
      rw [h2]
      have h3 := Real.add_one_le_exp (4 * lam * P * q * A * v₀ ^ q * h)
      linarith only [h1, h3]
    have hrpow_ratio : (dampedY A P c₀ K lam s) ^ (-α) ≤
        Real.exp (α * (4 * lam * P * q * A * v₀ ^ q * h)) *
          (dampedY A P c₀ K lam (s + h)) ^ (-α) := by
      have h1 := Real.rpow_le_rpow (div_pos hysh hys).le hy_div_le hα.le
      rw [← Real.exp_mul, mul_comm _ α, Real.div_rpow hysh.le hys.le] at h1
      have h2 : (dampedY A P c₀ K lam (s + h)) ^ α ≤
          Real.exp (α * (4 * lam * P * q * A * v₀ ^ q * h)) * (dampedY A P c₀ K lam s) ^ α :=
        (div_le_iff₀ (Real.rpow_pos_of_pos hys α)).mp h1
      rw [Real.rpow_neg hys.le, Real.rpow_neg hysh.le]
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (inv_pos.mpr (Real.rpow_pos_of_pos hysh α)).le)
        (inv_pos.mpr (Real.rpow_pos_of_pos hys α)).le
      have hL : (dampedY A P c₀ K lam (s + h) ^ α)⁻¹ * dampedY A P c₀ K lam (s + h) ^ α *
          (dampedY A P c₀ K lam s ^ α)⁻¹ = (dampedY A P c₀ K lam s ^ α)⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos hysh α).ne']
      have hR : (dampedY A P c₀ K lam (s + h) ^ α)⁻¹ *
          (Real.exp (α * (4 * lam * P * q * A * v₀ ^ q * h)) * dampedY A P c₀ K lam s ^ α) *
          (dampedY A P c₀ K lam s ^ α)⁻¹ =
          Real.exp (α * (4 * lam * P * q * A * v₀ ^ q * h)) *
            (dampedY A P c₀ K lam (s + h) ^ α)⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos hys α).ne']
      linarith only [hmul, hL, hR]
    have hexp_ratio : Real.exp (-4 * lam * P * q * c₀ * s) =
        Real.exp (4 * lam * P * q * c₀ * h) * Real.exp (-4 * lam * P * q * c₀ * (s + h)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_Mh_le : Real.exp (M * h) ≤ lam⁻¹ := by
      calc
        Real.exp (M * h) ≤ Real.exp (-Real.log lam) := Real.exp_le_exp.mpr hMh
        _ = lam⁻¹ := by rw [Real.exp_neg, Real.exp_log hlam0]
    rw [hg_eq hs, hg_eq hsh, hexp_ratio]
    have hPK_pos : 0 ≤ 2 * P * K := by positivity
    have hmain : 2 * P * K * (dampedY A P c₀ K lam s) ^ (-α) *
        (Real.exp (4 * lam * P * q * c₀ * h) * Real.exp (-4 * lam * P * q * c₀ * (s + h))) ≤
        Real.exp (M * h) *
          (2 * P * K * (dampedY A P c₀ K lam (s + h)) ^ (-α) *
            Real.exp (-4 * lam * P * q * c₀ * (s + h))) := by
      have h1 := mul_le_mul_of_nonneg_left hrpow_ratio hPK_pos
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg (Real.exp_pos (4 * lam * P * q * c₀ * h)).le
          (Real.exp_pos (-4 * lam * P * q * c₀ * (s + h))).le)
      refine h2.trans_eq ?_
      have hE : Real.exp (M * h) =
          Real.exp (α * (4 * lam * P * q * A * v₀ ^ q * h)) *
            Real.exp (4 * lam * P * q * c₀ * h) := by
        rw [← Real.exp_add]
        congr 1
        dsimp [M]
        ring
      rw [hE]
      ring
    have hlam_mul : lam * Real.exp (M * h) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hexp_Mh_le hlam0.le
      rwa [mul_inv_cancel₀ hlam0.ne'] at this
    calc
      lam * (2 * P * K * (dampedY A P c₀ K lam s) ^ (-α) *
          (Real.exp (4 * lam * P * q * c₀ * h) * Real.exp (-4 * lam * P * q * c₀ * (s + h))))
        ≤ lam * (Real.exp (M * h) *
            (2 * P * K * (dampedY A P c₀ K lam (s + h)) ^ (-α) *
              Real.exp (-4 * lam * P * q * c₀ * (s + h)))) :=
          mul_le_mul_of_nonneg_left hmain hlam0.le
      _ = (lam * Real.exp (M * h)) *
            (2 * P * K * (dampedY A P c₀ K lam (s + h)) ^ (-α) *
              Real.exp (-4 * lam * P * q * c₀ * (s + h))) := by ring
      _ ≤ 1 * (2 * P * K * (dampedY A P c₀ K lam (s + h)) ^ (-α) *
            Real.exp (-4 * lam * P * q * c₀ * (s + h))) :=
          mul_le_mul_of_nonneg_right hlam_mul (by positivity)
      _ = _ := one_mul _
  -- Derivative of `dampedR` on `[0, ∞)` and Mean Value Theorem on `[s, s + h]`.
  have hR_deriv : ∀ {x : ℝ}, 0 ≤ x → HasDerivAt (dampedR A P c₀ K lam) (-lam * g x) x := by
    intro x hx
    have hyx := hy_pos hx
    have hy_deriv : HasDerivAt (dampedY A P c₀ K lam)
        (4 * lam * P * q * K * Real.exp (-4 * lam * P * q * c₀ * x)) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ -4 * lam * P * q * c₀ * u) (-4 * lam * P * q * c₀) x := by
        simpa using (hasDerivAt_id' x).const_mul (-4 * lam * P * q * c₀)
      have hsub := (hasDerivAt_const x A).fun_sub (hlin.exp.const_mul K)
      have hdiv := hsub.div_const c₀
      have hderiv_eq :
          (0 - K * (Real.exp (-4 * lam * P * q * c₀ * x) * (-4 * lam * P * q * c₀))) / c₀ =
          4 * lam * P * q * K * Real.exp (-4 * lam * P * q * c₀ * x) := by
        have : (0 - K * (Real.exp (-4 * lam * P * q * c₀ * x) * (-4 * lam * P * q * c₀))) =
            (4 * lam * P * q * K * Real.exp (-4 * lam * P * q * c₀ * x)) * c₀ := by ring
        rw [this, mul_div_cancel_right₀ _ hc₀.ne']
      rw [hderiv_eq] at hdiv
      exact hdiv
    have hpow := hy_deriv.rpow_const (p := -1 / (2 * q)) (Or.inl hyx.ne')
    have hpow_eq :
        4 * lam * P * q * K * Real.exp (-4 * lam * P * q * c₀ * x) * (-1 / (2 * q)) *
          dampedY A P c₀ K lam x ^ (-1 / (2 * q) - 1) = -lam * g x := by
      dsimp [g]
      rw [damped_diff_eq hP hc₀ hyx, rpow_neg_inv_sub_one hyx]
      change 4 * lam * P * q * K * Real.exp (-4 * lam * P * q * c₀ * x) * (-1 / (2 * q)) *
          (dampedR A P c₀ K lam x / dampedY A P c₀ K lam x) =
        -lam * (2 * dampedR A P c₀ K lam x *
          (P * K * Real.exp (-4 * lam * P * q * c₀ * x) / dampedY A P c₀ K lam x))
      field_simp [hq.ne', hyx.ne']
      ring
    rw [hpow_eq] at hpow
    exact hpow
  have hlt : s < s + h := lt_add_of_pos_right s hh
  have hcont : ContinuousOn (dampedR A P c₀ K lam) (Icc s (s + h)) :=
    fun x hx ↦ (hR_deriv (hs.trans hx.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Ioo s (s + h), HasDerivAt (dampedR A P c₀ K lam) (-lam * g x) x :=
    fun x hx ↦ hR_deriv (hs.trans hx.1.le)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (dampedR A P c₀ K lam)
    (fun x ↦ -lam * g x) hlt hcont hdiff
  have hsub_eq : dampedR A P c₀ K lam s - dampedR A P c₀ K lam (s + h) = h * (lam * g ξ) := by
    have hden : (s + h) - s = h := by ring
    rw [hden, eq_div_iff hh.ne'] at hslope
    linarith only [hslope]
  have hstep1 : lam * g ξ ≤ g (s + h) :=
    (mul_le_mul_of_nonneg_left (hg_anti hs hξ.1.le) hlam0.le).trans hg_ratio
  have hstep2 : dampedR A P c₀ K lam s - dampedR A P c₀ K lam (s + h) ≤ h * g (s + h) := by
    rw [hsub_eq]
    exact mul_le_mul_of_nonneg_left hstep1 hh.le
  dsimp [g, q] at hstep2
  linarith only [hstep2]

/-- **D2–D3 Theorem 3.3, scalar barrier lemma.**
Given `P > 1`, `A, c₀, t > 0`, `u₀ ≥ 0`, and `b > shkPowerInstantBound A P c₀ t`,
there exists `δ > 0` such that for every `0 < τ ≤ δ`, `τ * c₀ < 1 / 4` and there is a positive
sequence `R : ℕ → ℝ` satisfying the initial cap `u₀ ≤ (R 0)²`, the super-equilibrium condition
`0 ≤ A * P * (R (n + 1)²) ^ (P - 1) - P * c₀`, the discrete barrier recurrence with effective
step `τ * (1 - τ * c₀ / 3)`, and the terminal bound `(R n / (1 - τ * c₀))² ≤ b` whenever
`(n : ℝ) * τ = t`. -/
theorem exists_shkPower_barrier {A P c₀ t u₀ b : ℝ}
    (hP : 1 < P) (hA : 0 < A) (hc₀ : 0 < c₀) (ht : 0 < t) (_hu₀ : 0 ≤ u₀)
    (hb : shkPowerInstantBound A P c₀ t < b) :
    ∃ δ > 0, ∀ {τ : ℝ}, 0 < τ → τ ≤ δ →
      τ * c₀ < 1 / 4 ∧
      ∃ R : ℕ → ℝ,
        (∀ n, 0 < R n) ∧
        u₀ ≤ R 0 ^ 2 ∧
        (∀ n, 0 ≤ A * P * (R (n + 1) ^ 2) ^ (P - 1) - P * c₀) ∧
        (∀ n, R n ≤ R (n + 1) * (1 + 2 * τ * (1 - τ * c₀ / 3) *
          (A * P * (R (n + 1) ^ 2) ^ (P - 1) - P * c₀))) ∧
        (∀ n : ℕ, (n : ℝ) * τ = t → (R n / (1 - τ * c₀)) ^ 2 ≤ b) := by
  let q : ℝ := P - 1
  have hq : 0 < q := sub_pos.mpr hP
  have hP0 : 0 < P := zero_lt_one.trans hP
  -- Raise initial cap strictly above equilibrium `(c₀ / A) ^ (1 / q)`.
  let ueq : ℝ := (c₀ / A) ^ (1 / q)
  have hueq_pos : 0 < ueq := Real.rpow_pos_of_pos (div_pos hc₀ hA) _
  let v₀ : ℝ := max u₀ (ueq + 1)
  have hu₀_le_v₀ : u₀ ≤ v₀ := le_max_left _ _
  have hueq_lt_v₀ : ueq < v₀ := lt_of_lt_of_le (lt_add_one ueq) (le_max_right _ _)
  have hv₀_pos : 0 < v₀ := hueq_pos.trans hueq_lt_v₀
  have hv₀_pow_gt : c₀ / A < v₀ ^ q := by
    have h1 : ueq ^ q < v₀ ^ q := Real.rpow_lt_rpow hueq_pos.le hueq_lt_v₀ hq
    have h2 : ueq ^ q = c₀ / A := by
      dsimp [ueq]
      rw [← Real.rpow_mul (div_pos hc₀ hA).le, one_div_mul_cancel hq.ne', Real.rpow_one]
    rwa [h2] at h1
  have hv₀_inv_pos : 0 < v₀ ^ (-q) := Real.rpow_pos_of_pos hv₀_pos (-q)
  let K : ℝ := A - c₀ * v₀ ^ (-q)
  have hK_pos : 0 < K := by
    dsimp [K]
    have h1 : c₀ < A * v₀ ^ q := (div_lt_iff₀' hA).mp hv₀_pow_gt
    have h2 : c₀ * v₀ ^ (-q) < A * v₀ ^ q * v₀ ^ (-q) :=
      mul_lt_mul_of_pos_right h1 hv₀_inv_pos
    have h3 : v₀ ^ q * v₀ ^ (-q) = 1 := by
      rw [← Real.rpow_add hv₀_pos, add_neg_cancel, Real.rpow_zero]
    rw [mul_assoc, h3, mul_one] at h2
    linarith only [h2]
  have hK_lt_A : K < A := by
    dsimp [K]
    have hpos : 0 < c₀ * v₀ ^ (-q) := mul_pos hc₀ hv₀_inv_pos
    linarith only [hpos]
  have hAK_eq : (A - K) / c₀ = v₀ ^ (-q) := by
    dsimp [K]
    simp only [sub_sub_cancel]
    field_simp [hc₀.ne']
  have hy_pos : ∀ {lam s : ℝ}, 0 ≤ lam → 0 ≤ s → 0 < dampedY A P c₀ K lam s := by
    intro lam s hlam hs
    exact hv₀_inv_pos.trans_le (hAK_eq ▸ dampedY_ge hP hc₀ hK_pos hlam hs)
  have hy_zero : ∀ lam : ℝ, dampedY A P c₀ K lam 0 = v₀ ^ (-q) := by
    intro lam
    dsimp [dampedY, K]
    simp only [mul_zero, Real.exp_zero, mul_one, sub_sub_cancel]
    field_simp [hc₀.ne']
  let u (lam s : ℝ) : ℝ := (dampedY A P c₀ K lam s) ^ (-1 / q)
  -- At lam = 1, u 1 t < shkPowerInstantBound A P c₀ t < b.
  have hu1_lt_b : u 1 t < b := by
    have hE_pos : 0 < 1 - Real.exp (-4 * P * q * c₀ * t) := by
      have hlt : Real.exp (-4 * P * q * c₀ * t) < 1 := by
        rw [Real.exp_lt_one_iff]
        have hpos : 0 < 4 * P * q * c₀ * t := by positivity
        linarith only [hpos]
      linarith only [hlt]
    have hden_pos : 0 < A * (1 - Real.exp (-4 * P * q * c₀ * t)) := mul_pos hA hE_pos
    have hy1_gt : (A * (1 - Real.exp (-4 * P * q * c₀ * t))) / c₀ < dampedY A P c₀ K 1 t := by
      dsimp [dampedY, q]
      rw [div_lt_div_iff_of_pos_right hc₀]
      have hexp_eq : -4 * 1 * P * (P - 1) * c₀ * t = -4 * P * (P - 1) * c₀ * t := by ring
      rw [hexp_eq]
      have hexp_pos : 0 < Real.exp (-4 * P * (P - 1) * c₀ * t) := Real.exp_pos _
      have hmul := mul_lt_mul_of_pos_right hK_lt_A hexp_pos
      linarith only [hmul]
    have hinv_lt : (dampedY A P c₀ K 1 t)⁻¹ < c₀ / (A * (1 - Real.exp (-4 * P * q * c₀ * t))) := by
      have h1 := inv_strictAnti₀ (div_pos hden_pos hc₀) hy1_gt
      exact h1.trans_eq (inv_div _ _)
    have hu1_eq : u 1 t = (dampedY A P c₀ K 1 t)⁻¹ ^ (1 / q) := by
      dsimp [u]
      rw [Real.inv_rpow (hy_pos zero_le_one ht.le).le, ← Real.rpow_neg (hy_pos zero_le_one ht.le).le]
      congr 1
      ring
    have hu1_lt_B : u 1 t < shkPowerInstantBound A P c₀ t := by
      rw [hu1_eq]
      exact Real.rpow_lt_rpow (inv_pos.mpr (hy_pos zero_le_one ht.le)).le hinv_lt (one_div_pos.mpr hq)
    exact hu1_lt_B.trans hb
  -- Pick a fixed lam ∈ (0, 1) with u lam t < b.
  have hcont_lam : ContinuousAt (fun lam : ℝ ↦ u lam t) 1 := by
    have hyc : ContinuousAt (fun lam : ℝ ↦ dampedY A P c₀ K lam t) 1 := by
      unfold dampedY
      fun_prop
    exact hyc.rpow_const (Or.inl (hy_pos zero_le_one ht.le).ne')
  have hIoo_lam : ∀ᶠ lam : ℝ in 𝓝[<] (1 : ℝ), 0 < lam ∧ lam < 1 :=
    ((lt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  have hlt_lam : ∀ᶠ lam : ℝ in 𝓝[<] (1 : ℝ), u lam t < b :=
    (hcont_lam.tendsto.mono_left nhdsWithin_le_nhds).eventually (gt_mem_nhds hu1_lt_b)
  have : NeBot (𝓝[<] (1 : ℝ)) := nhdsLT_neBot_of_exists_lt ⟨0, zero_lt_one⟩
  obtain ⟨lam, ⟨hlam0, hlam1⟩, hulam_lt⟩ := (hIoo_lam.and hlt_lam).exists
  -- Choose δ₁ > 0 so the terminal ratio stays < b for 0 < τ ≤ δ₁.
  have hcont_tau : ContinuousAt (fun τ : ℝ ↦ u lam (t * (1 - τ * c₀ / 3)) / (1 - τ * c₀) ^ 2) 0 := by
    have hy_tau : ContinuousAt (fun τ : ℝ ↦ dampedY A P c₀ K lam (t * (1 - τ * c₀ / 3))) 0 := by
      unfold dampedY
      fun_prop
    have hy0_ne : dampedY A P c₀ K lam (t * (1 - 0 * c₀ / 3)) ≠ 0 := by
      simpa using (hy_pos hlam0.le ht.le).ne'
    have hu_tau : ContinuousAt (fun τ : ℝ ↦ u lam (t * (1 - τ * c₀ / 3))) 0 :=
      hy_tau.rpow_const (Or.inl hy0_ne)
    have hden_tau : ContinuousAt (fun τ : ℝ ↦ (1 - τ * c₀) ^ 2) 0 := by fun_prop
    exact hu_tau.div hden_tau (by norm_num)
  obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.tendsto_nhds_nhds.mp hcont_tau.tendsto
    (b - u lam t) (sub_pos.mpr hulam_lt)
  let M : ℝ := (1 + 1 / (2 * q)) * (4 * lam * P * q * A * v₀ ^ q) + 4 * lam * P * q * c₀
  have hM_pos : 0 < M := by
    have h1 : 0 < (1 + 1 / (2 * q)) * (4 * lam * P * q * A * v₀ ^ q) := by positivity
    have h2 : 0 < 4 * lam * P * q * c₀ := by positivity
    linarith only [h1, h2]
  have hlog_pos : 0 < -Real.log lam := by
    have := Real.log_neg hlam0 hlam1
    linarith only [this]
  let δ : ℝ := min (δ₁ / 2) (min (1 / (5 * c₀)) ((-Real.log lam) / M))
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos)
    (lt_min (by positivity) (div_pos hlog_pos hM_pos))
  refine ⟨δ, hδ_pos, ?_⟩
  intro τ hτ0 hτδ
  have hτ_lt_δ₁ : τ < δ₁ := (hτδ.trans (min_le_left _ _)).trans_lt (half_lt_self hδ₁_pos)
  have hτ_small5 : τ ≤ 1 / (5 * c₀) := hτδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ_log : τ ≤ (-Real.log lam) / M := hτδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτc₀_lt : τ * c₀ < 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_right hτ_small5 hc₀.le
    have heq : 1 / (5 * c₀) * c₀ = 1 / 5 := by field_simp [hc₀.ne']
    linarith only [h1, heq]
  refine ⟨hτc₀_lt, ?_⟩
  let h : ℝ := τ * (1 - τ * c₀ / 3)
  have hσ_pos : 0 < 1 - τ * c₀ / 3 := by linarith only [hτc₀_lt]
  have hh_pos : 0 < h := mul_pos hτ0 hσ_pos
  have hh_le_τ : h ≤ τ := by
    dsimp [h]
    have hσ_le : 1 - τ * c₀ / 3 ≤ 1 := by
      have : 0 ≤ τ * c₀ / 3 := by positivity
      linarith only [this]
    have h1 := mul_le_mul_of_nonneg_left hσ_le hτ0.le
    rwa [mul_one] at h1
  have hMh_le : M * h ≤ -Real.log lam :=
    (le_div_iff₀' hM_pos).mp (hh_le_τ.trans hτ_log)
  refine ⟨fun n : ℕ ↦ dampedR A P c₀ K lam ((n : ℝ) * h), ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact Real.rpow_pos_of_pos (hy_pos hlam0.le (mul_nonneg (Nat.cast_nonneg n) hh_pos.le)) _
  · simp only [Nat.cast_zero, zero_mul]
    rw [dampedR, rpow_neg_inv_sq (hy_pos hlam0.le le_rfl) hq, hy_zero lam,
      ← Real.rpow_mul hv₀_pos.le]
    have heq : -q * (-1 / q) = 1 := by field_simp [hq.ne']
    rw [heq, Real.rpow_one]
    exact hu₀_le_v₀
  · intro n
    have hsn1 : 0 ≤ ((n + 1 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    have hy1 := hy_pos hlam0.le hsn1
    rw [damped_diff_eq hP hc₀ hy1]
    positivity
  · intro n
    dsimp only
    have hsn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    have hsn1 : ((n + 1 : ℕ) : ℝ) * h = (n : ℝ) * h + h := by push_cast; ring
    rw [hsn1]
    have hstep := dampedR_step_le hP hA hc₀ hv₀_pos rfl hK_pos hK_lt_A hlam0 hh_pos hsn hMh_le
    simpa only [h, mul_assoc] using hstep
  · intro n hnt
    dsimp only
    have hnh : (n : ℝ) * h = t * (1 - τ * c₀ / 3) := by
      dsimp [h]
      rw [← mul_assoc, hnt]
    have hsn : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh_pos.le
    rw [div_pow, dampedR, rpow_neg_inv_sq (hy_pos hlam0.le hsn) hq, hnh]
    have hdist_lt := hδ₁_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hτ0]
      exact hτ_lt_δ₁)
    rw [Real.dist_eq] at hdist_lt
    have hval0 : u lam (t * (1 - 0 * c₀ / 3)) / (1 - 0 * c₀) ^ 2 = u lam t := by simp
    rw [hval0] at hdist_lt
    have hle := (abs_lt.mp hdist_lt).2
    dsimp [u, q] at hle
    linarith only [hle]

private theorem shkPowerInstantBound_den_pos {A P C t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hC : 0 < C) (ht : 0 < t) :
    0 < A * (1 - Real.exp (-4 * P * (P - 1) * C * t)) := by
  have hP₀ : 0 < P := zero_lt_one.trans hP
  have hP₁ : 0 < P - 1 := sub_pos.mpr hP
  have hn : -4 * P * (P - 1) * C * t < 0 := by
    rw [show -4 * P * (P - 1) * C * t = -(4 * P * (P - 1) * C * t) by ring]
    exact neg_neg_of_pos (by positivity)
  exact mul_pos hA (sub_pos.mpr (Real.exp_lt_one_iff.mpr hn))

theorem shkPowerInstantBound_pos {A P C t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hC : 0 < C) (ht : 0 < t) :
    0 < shkPowerInstantBound A P C t :=
  Real.rpow_pos_of_pos (div_pos hC (shkPowerInstantBound_den_pos hA hP hC ht)) _

/-- Increasing the coefficient of the maximal power improves the density bound. Author: codex. -/
theorem shkPowerInstantBound_antitone_coefficient {A A' P C t : ℝ}
    (hA : 0 < A) (hAA' : A ≤ A') (hP : 1 < P) (hC : 0 < C) (ht : 0 < t) :
    shkPowerInstantBound A' P C t ≤ shkPowerInstantBound A P C t := by
  have he : 0 < 1 - Real.exp (-4 * P * (P - 1) * C * t) := by
    simpa only [one_mul] using shkPowerInstantBound_den_pos one_pos hP hC ht
  unfold shkPowerInstantBound
  exact Real.rpow_le_rpow (div_nonneg hC.le (mul_nonneg (hA.le.trans hAA') he.le))
    (div_le_div_of_nonneg_left hC.le (mul_pos hA he) (mul_le_mul_of_nonneg_right hAA' he.le))
    (one_div_pos.mpr (sub_pos.mpr hP)).le

-- antigravity, integrated by codex.
/-- The instant `L^∞` regularisation envelope `shkPowerInstantBound A P C t` is antitone in `t > 0`:
any later time `t ≥ s > 0` inherits the density cap from time `s`. -/
theorem shkPowerInstantBound_antitone_time {A P C s t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hC : 0 < C) (hs : 0 < s) (hst : s ≤ t) :
    shkPowerInstantBound A P C t ≤ shkPowerInstantBound A P C s := by
  have hP0 : 0 < P := zero_lt_one.trans hP
  have hP1 : 0 < P - 1 := sub_pos.mpr hP
  have hcoef : 0 ≤ 4 * P * (P - 1) * C := by positivity
  have hexp_le : Real.exp (-4 * P * (P - 1) * C * t) ≤
      Real.exp (-4 * P * (P - 1) * C * s) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hst hcoef
    linarith only [hmul]
  have hs_neg : -4 * P * (P - 1) * C * s < 0 := by
    have hpos : 0 < 4 * P * (P - 1) * C * s := by positivity
    linarith only [hpos]
  have h1s_pos : 0 < 1 - Real.exp (-4 * P * (P - 1) * C * s) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr hs_neg)
  have hden_le : A * (1 - Real.exp (-4 * P * (P - 1) * C * s)) ≤
      A * (1 - Real.exp (-4 * P * (P - 1) * C * t)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hexp_le]) hA.le
  have hden_s_pos : 0 < A * (1 - Real.exp (-4 * P * (P - 1) * C * s)) :=
    mul_pos hA h1s_pos
  have hden_t_pos : 0 < A * (1 - Real.exp (-4 * P * (P - 1) * C * t)) :=
    hden_s_pos.trans_le hden_le
  unfold shkPowerInstantBound
  exact Real.rpow_le_rpow (div_nonneg hC.le hden_t_pos.le)
    (div_le_div_of_nonneg_left hC.le hden_s_pos hden_le)
    (one_div_pos.mpr hP1).le

/-- Strictly larger energy sublevels can approach the initial finite energy in (3.7). -/
theorem shkPowerInstantBound_continuousAt_energy {A P C t : ℝ}
    (hA : 0 < A) (hP : 1 < P) (hC : 0 < C) (ht : 0 < t) :
    ContinuousAt (fun c ↦ shkPowerInstantBound A P c t) C := by
  have hP₁ : 0 < P - 1 := sub_pos.mpr hP
  have hd : ContinuousAt (fun c : ℝ ↦ A * (1 - Real.exp (-4 * P * (P - 1) * c * t))) C := by fun_prop
  exact (Real.continuous_rpow_const (show 0 ≤ 1 / (P - 1) by positivity)).continuousAt.comp
    (continuousAt_id.div hd (shkPowerInstantBound_den_pos hA hP hC ht).ne')

end EVIPaper.Sec8
