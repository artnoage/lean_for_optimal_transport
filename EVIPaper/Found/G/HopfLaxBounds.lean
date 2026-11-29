module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.HopfLaxAttainment
public import EVIPaper.Found.G.HopfLaxRay
public import Mathlib.Data.EReal.Inv
import Mathlib.Tactic

/-! codex. Sharp order bounds and the persistent lower endpoint of the forward Hopf–Lax operator. -/

@[expose] public section

namespace EVIPaper

open scoped NNReal

/-- Increasing the initial value increases the minimum of the action on each ray. -/
theorem hopfLaxKernel_mono {t k : ℝ} (ht : 0 < t) (hk : 0 ≤ k) :
    Monotone (hopfLaxKernel t k) := by
  intro a b hab
  have h (s : ℝ≥0) : hopfLaxRay t k a 1 s ≤ hopfLaxRay t k b 1 s := by
    apply add_le_add_left
    exact mul_le_mul_of_nonneg_right hab (EReal.coe_nonneg.mpr (sq_nonneg _))
  simpa only [iInf_hopfLaxRay_one_eq_kernel ht, max_eq_left hk] using iInf_mono h

variable {X : Type*} [PseudoMetricSpace X]

theorem forwardHopfLax_mono {t : ℝ} (ht : 0 < t) {u v : X → EReal} (huv : u ≤ v) (x : X) :
    forwardHopfLax t u x ≤ forwardHopfLax t v x := by
  rw [forwardHopfLax_of_pos ht, forwardHopfLax_of_pos ht]
  exact iInf_mono fun y ↦ hopfLaxKernel_mono ht (hopfLaxCos_nonneg dist_nonneg) (huv y)

private theorem hopfLaxKernel_one_le {t k : ℝ} (ht : 0 < t)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) (a : EReal) : hopfLaxKernel t 1 a ≤ hopfLaxKernel t k a := by
  induction a using EReal.rec with
  | bot => simp
  | top => simp
  | coe v =>
    rcases lt_trichotomy (1 + 2 * t * v) 0 with hn | hz | hp
    · simp [hopfLaxKernel_negative hn]
    · rw [hopfLaxKernel_critical_pos hz zero_lt_one]
      exact bot_le
    · rw [hopfLaxKernel_regular hp, hopfLaxKernel_regular hp, EReal.coe_le_coe_iff]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sub_le_sub_left
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hk₀ (sub_nonneg.mpr hk₁)]) hp.le

/-- On a constant potential the infimum is attained at the source point. -/
theorem forwardHopfLax_const {t : ℝ} (ht : 0 < t) (a : EReal) (x : X) :
    forwardHopfLax t (fun _ ↦ a) x = hopfLaxKernel t 1 a := by
  apply le_antisymm
  · simpa only [dist_self, hopfLaxCos_zero] using forwardHopfLax_le_kernel ht (fun _ ↦ a) x x
  · rw [forwardHopfLax_of_pos ht]
    exact le_iInf fun y ↦ hopfLaxKernel_one_le ht (hopfLaxCos_nonneg dist_nonneg)
      (hopfLaxCos_le_one _) a

/-- The source's scalar evolution of a finite constant, including every subcritical time. -/
theorem hopfLaxKernel_one_regular {t v : ℝ} (ht : 0 < t) (hd : 0 < 1 + 2 * t * v) :
    hopfLaxKernel t 1 (v : EReal) = ((v / (1 + 2 * t * v) : ℝ) : EReal) := by
  rw [hopfLaxKernel_regular hd]
  apply congrArg (fun z : ℝ ↦ (z : EReal))
  field_simp [ht.ne', hd.ne']
  ring

theorem hopfLaxKernel_floor {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    hopfLaxKernel t 1 ((-1 / 2 : ℝ) : EReal) = ((-1 / (2 * (1 - t)) : ℝ) : EReal) := by
  rw [hopfLaxKernel_one_regular ht (by linarith : 0 < 1 + 2 * t * (-1 / 2))]
  congr 1
  rw [show 1 + 2 * t * (-1 / 2) = 1 - t by ring]
  field_simp [(sub_pos.mpr ht').ne']

/-- Sharp comparison with both constant evolutions in (4.16). The upper constant may be infinite. -/
theorem forwardHopfLax_sharp_bounds {t : ℝ} (ht : 0 < t) (u : X → EReal) {a b : EReal}
    (ha : ∀ y, a ≤ u y) (hb : ∀ y, u y ≤ b) (x : X) :
    hopfLaxKernel t 1 a ≤ forwardHopfLax t u x ∧ forwardHopfLax t u x ≤ hopfLaxKernel t 1 b := by
  rw [← forwardHopfLax_const ht a x, ← forwardHopfLax_const ht b x]
  exact ⟨forwardHopfLax_mono ht ha x, forwardHopfLax_mono ht hb x⟩

theorem forwardHopfLax_real_bounds {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu₀ : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    ((-1 / (2 * (1 - t)) : ℝ) : EReal) ≤ forwardHopfLax t u x ∧
      forwardHopfLax t u x ≤ ((1 / (2 * t) : ℝ) : EReal) := by
  refine ⟨?_, forwardHopfLax_le_cap ht u x⟩
  rw [← hopfLaxKernel_floor ht ht', ← forwardHopfLax_const ht _ x]
  exact forwardHopfLax_mono ht hu₀ x

theorem forwardHopfLax_ne_top_and_ne_bot {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {u : X → EReal} (hu₀ : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : X) :
    forwardHopfLax t u x ≠ ⊤ ∧ forwardHopfLax t u x ≠ ⊥ := by
  obtain ⟨hlo, hhi⟩ := forwardHopfLax_real_bounds ht ht' hu₀ x
  exact ⟨(hhi.trans_lt (EReal.coe_lt_top _)).ne, ((EReal.bot_lt_coe _).trans_le hlo).ne'⟩

private theorem hopfLaxKernel_eq_floor {t k : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hk₀ : 0 ≤ k) (hk₁ : k ≤ 1) {a : EReal} (ha : ((-1 / 2 : ℝ) : EReal) ≤ a)
    (heq : hopfLaxKernel t k a = ((-1 / (2 * (1 - t)) : ℝ) : EReal)) :
    k = 1 ∧ a = ((-1 / 2 : ℝ) : EReal) := by
  have hf : -1 / (2 * (1-t)) < 1 / (2*t) :=
    lt_trans (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
  induction a using EReal.rec with
  | bot => simp at ha
  | top => exact False.elim (hf.ne (EReal.coe_injective (heq.symm.trans (hopfLaxKernel_top t k))))
  | coe v =>
    have hv := EReal.coe_le_coe_iff.mp ha
    have hd : 0 < 1 + 2 * t * v := by nlinarith only [ht', mul_nonneg ht.le (sub_nonneg.mpr hv)]
    rw [hopfLaxKernel_regular hd] at heq
    replace heq := EReal.coe_injective heq
    have hcoeff : k ^ 2 * (1 - t) = 1 + 2 * t * v := by
      field_simp [ht.ne', hd.ne', (sub_pos.mpr ht').ne'] at heq
      nlinarith only [heq]
    have hk₂ : k ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hk₁) (by linarith : 0 ≤ 1+k)]
    have hbase : 1 - t ≤ 1 + 2 * t * v := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hv)]
    have hk₂eq : k ^ 2 = 1 := by
      apply le_antisymm hk₂
      apply (mul_le_mul_iff_left₀ (sub_pos.mpr ht')).mp
      simpa only [one_mul, hcoeff] using hbase
    have hk : k = 1 := by nlinarith
    refine ⟨hk, congrArg (fun w : ℝ ↦ (w : EReal)) ?_⟩
    rw [hk, one_pow, one_mul] at hcoeff
    apply (mul_left_cancel₀ ht.ne' : t * v = t * (-1 / 2) → v = -1 / 2)
    linarith only [hcoeff]

/-- The least allowed value persists exactly at the starting point, as in (4.17). -/
theorem forwardHopfLax_eq_floor_iff {Y : Type*} [MetricSpace Y] [ProperSpace Y]
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) {u : Y → EReal} (hu : LowerSemicontinuous u)
    (hu₀ : ∀ y, ((-1 / 2 : ℝ) : EReal) ≤ u y) (x : Y) :
    forwardHopfLax t u x = ((-1 / (2 * (1 - t)) : ℝ) : EReal) ↔ u x = ((-1 / 2 : ℝ) : EReal) := by
  constructor
  · intro hval
    have hgap : forwardHopfLax t u x < ((1 / (2*t) : ℝ) : EReal) := by
      rw [hval, EReal.coe_lt_coe_iff]
      exact lt_trans (div_neg_of_neg_of_pos (by norm_num) (by positivity)) (by positivity)
    obtain ⟨⟨y, hy⟩, _, _⟩ :=
      forwardHopfLaxArgmin_nonempty_isCompact_subset_ball ht ht' hu hu₀ x hgap
    rw [mem_forwardHopfLaxArgmin_of_pos ht] at hy
    obtain ⟨hk, hv⟩ := hopfLaxKernel_eq_floor ht ht' (hopfLaxCos_nonneg dist_nonneg)
      (hopfLaxCos_le_one _) (hu₀ y) (hy.trans hval)
    have hxy : x = y := by
      by_contra hne
      have hd := dist_pos.mpr hne
      have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (le_refl (0 : ℝ))
        (min_le_right (dist x y) (Real.pi/2)) (lt_min hd Real.pi_div_two_pos)
      exact (by simpa only [hopfLaxCos, Real.cos_zero] using hlt : hopfLaxCos (dist x y) < 1).ne hk
    exact hxy ▸ hv
  · intro hx
    refine le_antisymm ?_ (forwardHopfLax_real_bounds ht ht' hu₀ x).1
    simpa only [dist_self, hopfLaxCos_zero, hx, hopfLaxKernel_floor ht ht'] using
      forwardHopfLax_le_kernel ht u x x

end EVIPaper
