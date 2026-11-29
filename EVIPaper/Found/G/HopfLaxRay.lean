module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxKernel
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Tactic

/-! Radial minimization for the generalized forward Hopf–Lax formula. Author: codex. -/

@[expose] public section

namespace EVIPaper

open scoped NNReal

/-- The cone Hopf–Lax objective on a ray with angular cosine `c`. -/
noncomputable def hopfLaxRay (t c : ℝ) (a : EReal) (r : ℝ) (s : ℝ≥0) : EReal :=
  a * (((s : ℝ) ^ 2 : ℝ) : EReal) + (((r ^ 2 + (s : ℝ) ^ 2 - 2 * r * (s : ℝ) * c) / (2 * t) : ℝ) : EReal)

@[simp] theorem hopfLaxRay_zero (t c : ℝ) (a : EReal) (r : ℝ) :
    hopfLaxRay t c a r 0 = ((r ^ 2 / (2 * t) : ℝ) : EReal) := by
  simp [hopfLaxRay]

private theorem hopfLaxRay_coe (t c v r : ℝ) (s : ℝ≥0) :
    hopfLaxRay t c (v : EReal) r s =
      (((v * (s : ℝ) ^ 2 + (r ^ 2 + (s : ℝ) ^ 2 - 2 * r * (s : ℝ) * c) / (2 * t)) : ℝ) : EReal) := by
  rw [hopfLaxRay, EReal.coe_add, EReal.coe_mul]

private theorem hopfLaxRay_square {t v : ℝ} (ht : t ≠ 0) (hD : 1 + 2 * t * v ≠ 0)
    (r s c k : ℝ) :
    v * s ^ 2 + (r ^ 2 + s ^ 2 - 2 * r * s * c) / (2 * t) =
      r ^ 2 / (2 * t) * (1 - k ^ 2 / (1 + 2 * t * v)) +
        (1 + 2 * t * v) / (2 * t) * (s - r * k / (1 + 2 * t * v)) ^ 2 +
        r * s * (k - c) / t := by
  set D := 1 + 2 * t * v with h
  calc
    _ = (r ^ 2 + D * s ^ 2 - 2 * r * s * c) / (2 * t) := by
      rw [h]
      field_simp [ht]
      ring
    _ = _ := by
      rw [sub_sq, div_pow]
      field_simp [ht, hD]
      ring

/-- The nonnegative minimizer of the strictly convex radial quadratic. -/
noncomputable def hopfLaxRayMinimizer {t c v r : ℝ} (hr : 0 ≤ r) (hD : 0 < 1 + 2 * t * v) : ℝ≥0 :=
  ⟨r * max c 0 / (1 + 2 * t * v), div_nonneg (mul_nonneg hr (le_max_right _ _)) hD.le⟩

/-- The clipped critical radius attains the minimum for every real angular parameter. -/
theorem hopfLaxRay_at_minimizer {t c v r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hD : 0 < 1 + 2 * t * v) :
    hopfLaxRay t c (v : EReal) r (hopfLaxRayMinimizer (c := c) hr hD) =
      ((r ^ 2 / (2 * t) * (1 - (max c 0) ^ 2 / (1 + 2 * t * v)) : ℝ) : EReal) := by
  rw [hopfLaxRay_coe, hopfLaxRay_square ht.ne' hD.ne' _ _ _ (max c 0)]
  apply congrArg (fun z : ℝ ↦ (z : EReal))
  rw [show (hopfLaxRayMinimizer (c := c) hr hD : ℝ) = r * max c 0 / (1 + 2 * t * v) from rfl]
  by_cases hc : 0 ≤ c
  · simp [max_eq_left hc]
  · simp [max_eq_right (le_of_not_ge hc)]

theorem iInf_hopfLaxRay_of_pos {t c v r : ℝ} (ht : 0 < t) (hr : 0 ≤ r) (hD : 0 < 1 + 2 * t * v) :
    (⨅ s : ℝ≥0, hopfLaxRay t c (v : EReal) r s) =
      ((r ^ 2 / (2 * t) * (1 - (max c 0) ^ 2 / (1 + 2 * t * v)) : ℝ) : EReal) := by
  refine le_antisymm ((iInf_le _ _).trans_eq (hopfLaxRay_at_minimizer ht hr hD)) (le_iInf fun s ↦ ?_)
  rw [hopfLaxRay_coe, EReal.coe_le_coe_iff, hopfLaxRay_square ht.ne' hD.ne' _ _ _ (max c 0)]
  have hsq := mul_nonneg (div_nonneg hD.le (show 0 ≤ 2 * t by positivity))
    (sq_nonneg ((s : ℝ) - r * max c 0 / (1 + 2 * t * v)))
  have hrem := div_nonneg (mul_nonneg (mul_nonneg hr s.2) (sub_nonneg.mpr (le_max_left c 0))) ht.le
  exact (le_add_of_nonneg_right hsq).trans (le_add_of_nonneg_right hrem)

/-- Infinite initial potential allows the apex as the sole radius of finite objective. -/
theorem iInf_hopfLaxRay_top (t c r : ℝ) :
    (⨅ s : ℝ≥0, hopfLaxRay t c ⊤ r s) = ((r ^ 2 / (2 * t) : ℝ) : EReal) := by
  refine le_antisymm ((iInf_le _ 0).trans_eq (hopfLaxRay_zero _ _ _ _)) (le_iInf fun s ↦ ?_)
  by_cases hs : s = 0
  · simp [hs]
  · have hp : 0 < (s : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hs)
    rw [hopfLaxRay, EReal.top_mul_coe_of_pos (sq_pos_of_pos hp), EReal.top_add_coe]
    exact le_top

private theorem hopfLaxRay_linear {t c v r : ℝ} (ht : 0 < t) (hD : 1 + 2 * t * v = 0) (s : ℝ≥0) :
    hopfLaxRay t c (v : EReal) r s = ((r ^ 2 / (2 * t) - (s : ℝ) * (r * c / t) : ℝ) : EReal) := by
  rw [hopfLaxRay_coe]
  apply congrArg (fun z : ℝ ↦ (z : EReal))
  calc
    _ = (r ^ 2 + (1 + 2 * t * v) * (s : ℝ) ^ 2) / (2 * t) - (s : ℝ) * (r * c / t) := by
      field_simp [ht.ne']
      ring
    _ = _ := by rw [hD]; simp

/-- At zero quadratic coefficient a strictly negative slope gives infimum `−∞`. -/
theorem iInf_hopfLaxRay_of_eq_zero_of_pos {t c v r : ℝ} (ht : 0 < t)
    (hD : 1 + 2 * t * v = 0) (hrc : 0 < r * c) :
    (⨅ s : ℝ≥0, hopfLaxRay t c (v : EReal) r s) = ⊥ := by
  apply (EReal.eq_bot_iff_forall_lt _).2
  intro y
  let x := (r ^ 2 / (2 * t) - y) / (r * c / t)
  let s : ℝ≥0 := ⟨max 0 x + 1, by positivity⟩
  have hx : x < (s : ℝ) := (le_max_right 0 x).trans_lt (lt_add_one _)
  have hbound := (div_lt_iff₀ (div_pos hrc ht)).mp hx
  refine (iInf_le _ s).trans_lt ?_
  rw [hopfLaxRay_linear ht hD, EReal.coe_lt_coe_iff]
  linarith

/-- At zero quadratic coefficient and nonnegative slope the apex attains the infimum. -/
theorem iInf_hopfLaxRay_of_eq_zero_of_nonpos {t c v r : ℝ} (ht : 0 < t)
    (hD : 1 + 2 * t * v = 0) (hrc : r * c ≤ 0) :
    (⨅ s : ℝ≥0, hopfLaxRay t c (v : EReal) r s) = ((r ^ 2 / (2 * t) : ℝ) : EReal) := by
  refine le_antisymm ((iInf_le _ 0).trans_eq (hopfLaxRay_zero _ _ _ _)) (le_iInf fun s ↦ ?_)
  rw [hopfLaxRay_linear ht hD, EReal.coe_le_coe_iff]
  have := mul_nonpos_of_nonneg_of_nonpos s.2 (div_nonpos_of_nonpos_of_nonneg hrc ht.le)
  rw [sub_eq_add_neg]
  exact le_add_of_nonneg_right (neg_nonneg.mpr this)

/-- A negative quadratic coefficient forces the radial infimum to `−∞`, regardless of the angle. -/
theorem iInf_hopfLaxRay_of_neg {t c v r : ℝ} (ht : 0 < t) (hD : 1 + 2 * t * v < 0) :
    (⨅ s : ℝ≥0, hopfLaxRay t c (v : EReal) r s) = ⊥ := by
  apply (EReal.eq_bot_iff_forall_lt _).2
  intro y
  let A := -(1 + 2 * t * v) / (2 * t)
  let p := r * c / t
  let b := r ^ 2 / (2 * t)
  have hA : 0 < A := div_pos (neg_pos.mpr hD) (by positivity)
  let u := max 0 (max ((1 - p) / A) (b - y))
  have hu : 0 ≤ u := le_max_left _ _
  let s : ℝ≥0 := ⟨u + 1, by positivity⟩
  have hus : u < (s : ℝ) := lt_add_one u
  have hs₁ : (1 - p) / A < (s : ℝ) :=
    ((le_max_left _ (b - y)).trans (le_max_right 0 _)).trans_lt hus
  have hs₂ : b - y < (s : ℝ) :=
    ((le_max_right ((1 - p) / A) _).trans (le_max_right 0 _)).trans_lt hus
  have hcoeff : 1 ≤ A * (s : ℝ) + p := by
    have h := (div_lt_iff₀ hA).mp hs₁
    rw [mul_comm (s : ℝ) A] at h
    exact (sub_lt_iff_lt_add.mp h).le
  have hprod : (s : ℝ) ≤ (s : ℝ) * (A * (s : ℝ) + p) := by
    calc
      (s : ℝ) = (s : ℝ) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hcoeff s.2
  refine (iInf_le _ s).trans_lt ?_
  rw [hopfLaxRay_coe, EReal.coe_lt_coe_iff]
  calc
    _ = b - (s : ℝ) * (A * (s : ℝ) + p) := by
      dsimp only [b, A, p]
      field_simp [ht.ne']
      ring
    _ < y := sub_lt_comm.mpr (hs₂.trans_le hprod)

/-- Infinite negative initial potential has value `−∞` at any positive test radius. -/
theorem iInf_hopfLaxRay_bot (t c r : ℝ) :
    (⨅ s : ℝ≥0, hopfLaxRay t c ⊥ r s) = ⊥ := by
  apply bot_unique
  exact (iInf_le _ (1 : ℝ≥0)).trans (by simp [hopfLaxRay])

/-- Minimizing along a ray at target radius one gives the kernel with the positive angular
cosine. This includes infinite initial values and every sign of the quadratic coefficient. -/
theorem iInf_hopfLaxRay_one_eq_kernel {t : ℝ} (ht : 0 < t) (c : ℝ) (a : EReal) :
    (⨅ s : ℝ≥0, hopfLaxRay t c a 1 s) = hopfLaxKernel t (max c 0) a := by
  induction a using EReal.rec with
  | bot => simp [iInf_hopfLaxRay_bot]
  | top => simp [iInf_hopfLaxRay_top]
  | coe v =>
    rcases lt_trichotomy (1 + 2 * t * v) 0 with hn | hz | hp
    · rw [iInf_hopfLaxRay_of_neg ht hn, hopfLaxKernel_negative hn]
    · by_cases hc : 0 < c
      · rw [max_eq_left hc.le, hopfLaxKernel_critical_pos hz hc]
        exact iInf_hopfLaxRay_of_eq_zero_of_pos ht hz (by simpa)
      · rw [max_eq_right (le_of_not_gt hc), hopfLaxKernel_critical_zero hz,
          iInf_hopfLaxRay_of_eq_zero_of_nonpos ht hz (by simpa using le_of_not_gt hc)]
        simp
    · rw [iInf_hopfLaxRay_of_pos ht zero_le_one hp, hopfLaxKernel_regular hp]
      simp

/-- Scaling the target radius gives its square times the explicit unit-radius kernel.
The initial lower bound also covers the zero target radius at the critical time. -/
theorem iInf_hopfLaxRay_eq_kernel_mul_sq {t r : ℝ} (ht : 0 < t) (hr : 0 ≤ r)
    (c : ℝ) (a : EReal) (ha : ((-1 / (2 * t) : ℝ) : EReal) ≤ a) :
    (⨅ s : ℝ≥0, hopfLaxRay t c a r s) = hopfLaxKernel t (max c 0) a * ((r ^ 2 : ℝ) : EReal) := by
  induction a using EReal.rec with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp ha))
  | top =>
    rw [iInf_hopfLaxRay_top, hopfLaxKernel_top, ← EReal.coe_mul]
    congr 1
    ring
  | coe v =>
    have hv := (div_le_iff₀ (by positivity : 0 < 2 * t)).mp (EReal.coe_le_coe_iff.mp ha)
    have hden : 0 ≤ 1 + 2 * t * v := by linarith [show v * (2 * t) = 2 * t * v by ring]
    obtain hz | hp := hden.eq_or_lt
    · have hD := hz.symm
      by_cases hc : 0 < c
      · rw [max_eq_left hc.le, hopfLaxKernel_critical_pos hD hc]
        obtain rfl | hpos := hr.eq_or_lt
        · simpa using iInf_hopfLaxRay_of_eq_zero_of_nonpos (c := c) (r := 0) ht hD (by simp)
        · rw [EReal.bot_mul_coe_of_pos (sq_pos_of_pos hpos)]
          exact iInf_hopfLaxRay_of_eq_zero_of_pos ht hD (mul_pos hpos hc)
      · rw [max_eq_right (le_of_not_gt hc), hopfLaxKernel_critical_zero hD,
          iInf_hopfLaxRay_of_eq_zero_of_nonpos ht hD (mul_nonpos_of_nonneg_of_nonpos hr (le_of_not_gt hc)),
          ← EReal.coe_mul]
        congr 1
        ring
    · rw [iInf_hopfLaxRay_of_pos ht hr hp, hopfLaxKernel_regular hp, ← EReal.coe_mul]
      congr 1
      ring

end EVIPaper
