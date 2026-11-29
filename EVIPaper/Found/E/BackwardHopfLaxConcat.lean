module

/- Part of the formalisation of "Convex energies and EVI flows in Hellinger--Kantorovich geometry"
   (V. Laschos). Written by the AI agents codex (OpenAI), antigravity (Google DeepMind) and
   claude (Anthropic) under the direction of Vaios Laschos. -/

public import EVIPaper.Found.G.BackwardHopfLax
public import EVIPaper.Found.E.HopfLaxConcat
import EVIPaper.Found.E.HopfLaxConeAttainment
import Mathlib.Tactic

/-! Backward contacts and their squared radial ratios in LMS23 (4.34). codex. -/

@[expose] public section

namespace EVIPaper

open scoped ENNReal

/-- The squared initial-to-final radius ratio in physical time. Taking the reciprocal in
the extended nonnegative reals includes zero final radius. -/
noncomputable def backwardHopfLaxRadialRatio (τ a : ℝ) (b : EReal) : ℝ≥0∞ :=
  (ENNReal.ofReal (hopfLaxRadialRatio τ (-b) (-a)))⁻¹

@[simp] theorem backwardHopfLaxRadialRatio_bot (τ a : ℝ) :
    backwardHopfLaxRadialRatio τ a ⊥ = ⊤ := by
  simp [backwardHopfLaxRadialRatio]

/-- The positive-time formula in the paper, with a positive finite numerator. A vanishing
denominator gives infinity. -/
theorem backwardHopfLaxRadialRatio_coe {τ a b : ℝ} (h : 0 < 1 - 2 * τ * b) :
    backwardHopfLaxRadialRatio τ a (b : EReal) =
      ENNReal.ofReal (1 - 2 * τ * b) / ENNReal.ofReal (1 + 2 * τ * a) := by
  rw [backwardHopfLaxRadialRatio, ← EReal.coe_neg, hopfLaxRadialRatio_coe]
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [ENNReal.ofReal_div_of_pos h, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr h).ne'))
      (Or.inl ENNReal.ofReal_ne_top), inv_inv, mul_comm, div_eq_mul_inv]

/-- At two ordered physical times with finite backward values, the numerator of the
printed ratio is strictly positive. The denominator may vanish at the terminal step. -/
theorem backwardHopfLaxRadialRatio_between_of_finite {X : Type*} [MetricSpace X]
    {s t a b : ℝ} (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    {u : X → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) {x y : X}
    (ha : backwardHopfLax (1 - s) u x = (a : EReal))
    (hb : backwardHopfLax (1 - t) u y = (b : EReal)) :
    0 < 1 - 2 * (t - s) * b ∧
      backwardHopfLaxRadialRatio (t - s) (backwardHopfLax (1 - s) u x).toReal
        (backwardHopfLax (1 - t) u y) =
        ENNReal.ofReal (1 - 2 * (t - s) * b) / ENNReal.ofReal (1 + 2 * (t - s) * a) := by
  have h := forwardHopfLax_between_strict_floor (s := 1 - t) (t := 1 - s)
    (sub_nonneg.mpr ht) (by linarith only [hst]) (by linarith only [hs]) (neg_terminal_ge_half hu) y
  have hval : forwardHopfLax (1 - t) (-u) y = ((-b : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← hb, backwardHopfLax, neg_neg]
  rw [sub_sub_sub_cancel_left, hval, EReal.coe_lt_coe_iff] at h
  have h' := (div_lt_iff₀ (show 0 < 2 * (t - s) by linarith only [hst])).mp h
  have hnum : 0 < 1 - 2 * (t - s) * b := by
    linarith only [h', show -b * (2 * (t - s)) = -(2 * (t - s) * b) by ring]
  refine ⟨hnum, ?_⟩
  rw [ha, hb, EReal.toReal_coe, backwardHopfLaxRadialRatio_coe hnum]

/-- The denominator in (4.34) is positive for two interior times. This also holds up
to physical time one when the terminal value at the earlier spatial point is finite. -/
theorem backwardHopfLaxRadialRatio_den_pos {X : Type*} [MetricSpace X] {s t a : ℝ}
    (hs : 0 < s) (hst : s < t) (ht : t ≤ 1)
    {u : X → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) {x : X}
    (ha : backwardHopfLax (1 - s) u x = (a : EReal)) (h : t < 1 ∨ u x ≠ ⊥) :
    0 < 1 + 2 * (t - s) * a := by
  have hτ : 0 < 1 - s := by linarith only [hst, ht]
  have hτ' : 1 - s < 1 := by linarith only [hs]
  have hval : forwardHopfLax (1 - s) (-u) x = ((-a : ℝ) : EReal) := by
    rw [EReal.coe_neg, ← ha, backwardHopfLax, neg_neg]
  have hcap := forwardHopfLax_le_cap hτ (-u) x
  have hgap : -a < 1 / (2 * (t - s)) := by
    rcases h with htime | hfinite
    · rw [hval, EReal.coe_le_coe_iff] at hcap
      exact hcap.trans_lt (one_div_lt_one_div_of_lt (by linarith only [hst])
        (by linarith only [htime]))
    · have hne : forwardHopfLax (1 - s) (-u) x ≠ ((1 / (2 * (1 - s)) : ℝ) : EReal) := by
        intro heq
        have htop := (forwardHopfLax_eq_cap_iff hτ hτ' (neg_terminal_ge_half hu) x).mp heq x
          (Metric.mem_ball_self Real.pi_div_two_pos)
        exact hfinite (EReal.neg_eq_top_iff.mp htop)
      have hlt := hcap.lt_of_ne hne
      rw [hval, EReal.coe_lt_coe_iff] at hlt
      exact hlt.trans_le (one_div_le_one_div_of_le (by linarith only [hst])
        (by linarith only [ht]))
  have hm := (lt_div_iff₀ (show 0 < 2 * (t - s) by linarith only [hst])).mp hgap
  linarith only [hm, show -a * (2 * (t - s)) = -(2 * (t - s) * a) by ring]

private theorem inv_ratio_finite (τ a b : ℝ) :
    (hopfLaxRadialRatio τ (-(b : EReal)) (-a))⁻¹ =
      (1 - 2 * τ * b) / (1 + 2 * τ * a) := by
  rw [← EReal.coe_neg, hopfLaxRadialRatio_coe]
  simp only [mul_neg, sub_neg_eq_add, ← sub_eq_add_neg, inv_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem backward_concat_reflected {t₀ t₁ t₂ : ℝ}
    (h₀ : 0 < t₀) (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ 1)
    {u : E → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) {x₀ x₁ x₂ : E}
    (h₀₁' : x₁ ∈ backwardHopfLaxArgmax (t₁ - t₀) (backwardHopfLax (1 - t₁) u) x₀)
    (h₁₂' : x₂ ∈ backwardHopfLaxArgmax (t₂ - t₁) (backwardHopfLax (1 - t₂) u) x₁) :
    x₂ ∈ backwardHopfLaxArgmax (t₂ - t₀) (backwardHopfLax (1 - t₂) u) x₀ ∧
      hopfLaxRadialRatio (t₂ - t₀) (-(backwardHopfLax (1 - t₂) u x₂))
          (-(backwardHopfLax (1 - t₀) u x₀).toReal) =
        hopfLaxRadialRatio (t₂ - t₁) (-(backwardHopfLax (1 - t₂) u x₂))
          (-(backwardHopfLax (1 - t₁) u x₁).toReal) *
        hopfLaxRadialRatio (t₁ - t₀) (-(backwardHopfLax (1 - t₁) u x₁))
          (-(backwardHopfLax (1 - t₀) u x₀).toReal) := by
  simp only [backwardHopfLaxArgmax, neg_backwardHopfLax] at h₀₁' h₁₂' ⊢
  have H := forwardHopfLaxArgmin_concat (t₀ := 1 - t₂) (t₁ := 1 - t₁) (t₂ := 1 - t₀)
    (sub_nonneg.mpr h₂) (by linarith only [h₁₂]) (by linarith only [h₀₁])
    (by linarith only [h₀]) (neg_terminal_ge_half hu) (x₀ := x₂) (x₁ := x₁) (x₂ := x₀)
  simp only [sub_sub_sub_cancel_left] at H
  simpa only [backwardHopfLax, EReal.toReal_neg_eq, neg_neg] using H h₁₂' h₀₁'

/-- LMS23 (4.34) for the backward sets of optimal points, with positive elapsed times
and the backward potentials in their physical time order. The final value may be
negative infinity and the long ratio may be infinite. -/
theorem backwardHopfLaxArgmax_concat {t₀ t₁ t₂ : ℝ}
    (h₀ : 0 < t₀) (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ 1)
    {u : E → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) {x₀ x₁ x₂ : E}
    (h₀₁' : x₁ ∈ backwardHopfLaxArgmax (t₁ - t₀) (backwardHopfLax (1 - t₁) u) x₀)
    (h₁₂' : x₂ ∈ backwardHopfLaxArgmax (t₂ - t₁) (backwardHopfLax (1 - t₂) u) x₁) :
    x₂ ∈ backwardHopfLaxArgmax (t₂ - t₀) (backwardHopfLax (1 - t₂) u) x₀ ∧
      backwardHopfLaxRadialRatio (t₂ - t₀) (backwardHopfLax (1 - t₀) u x₀).toReal
        (backwardHopfLax (1 - t₂) u x₂) =
      backwardHopfLaxRadialRatio (t₁ - t₀) (backwardHopfLax (1 - t₀) u x₀).toReal
        (backwardHopfLax (1 - t₁) u x₁) *
      backwardHopfLaxRadialRatio (t₂ - t₁) (backwardHopfLax (1 - t₁) u x₁).toReal
        (backwardHopfLax (1 - t₂) u x₂) := by
  obtain ⟨hmem, hmul⟩ := backward_concat_reflected h₀ h₀₁ h₁₂ h₂ hu h₀₁' h₁₂'
  have hu' := neg_terminal_ge_half hu
  have hs : 0 ≤ 1 - t₂ := sub_nonneg.mpr h₂
  have hst : 1 - t₂ < 1 - t₁ := by linarith only [h₁₂]
  have ht : 1 - t₁ < 1 := by linarith only [h₀, h₀₁]
  have hΔ : 1 - t₁ - (1 - t₂) = t₂ - t₁ := by ring
  have hf := forwardHopfLax_between_strict_floor hs hst ht hu' x₂
  rw [hΔ] at hf
  have hv := forwardHopfLax_ne_top_and_ne_bot (hs.trans_lt hst) ht hu' x₁
  have him := congrFun (forwardHopfLax_between hs hst ht.le (-u) hu') x₁
  rw [hΔ] at him
  have hcap := EReal.coe_le_coe_iff.mp ((EReal.coe_toReal hv.1 hv.2).le.trans
    (him.le.trans (forwardHopfLax_le_cap (sub_pos.mpr h₁₂) _ x₁)))
  have hn := hopfLaxRadialRatio_nonneg (sub_pos.mpr h₁₂) hf hcap
  refine ⟨hmem, ?_⟩
  simp only [backwardHopfLaxRadialRatio, backwardHopfLax, EReal.toReal_neg_eq, neg_neg] at hmul ⊢
  rw [hmul, ENNReal.ofReal_mul hn, ENNReal.mul_inv (Or.inr ENNReal.ofReal_ne_top)
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]

/-- With finite contact values this is the printed quotient identity for real numbers.
Real division is totalized; the extended identity above gives the radial meaning at a
singular denominator. -/
theorem backwardHopfLaxArgmax_concat_real {t₀ t₁ t₂ : ℝ}
    (h₀ : 0 < t₀) (h₀₁ : t₀ < t₁) (h₁₂ : t₁ < t₂) (h₂ : t₂ ≤ 1)
    {u : E → EReal} (hu : ∀ y, u y ≤ ((1 / 2 : ℝ) : EReal)) {x₀ x₁ x₂ : E}
    (h₀₁' : x₁ ∈ backwardHopfLaxArgmax (t₁ - t₀) (backwardHopfLax (1 - t₁) u) x₀)
    (h₁₂' : x₂ ∈ backwardHopfLaxArgmax (t₂ - t₁) (backwardHopfLax (1 - t₂) u) x₁)
    {a b c : ℝ} (ha : backwardHopfLax (1 - t₀) u x₀ = (a : EReal))
    (hb : backwardHopfLax (1 - t₁) u x₁ = (b : EReal))
    (hc : backwardHopfLax (1 - t₂) u x₂ = (c : EReal)) :
    (1 - 2 * (t₂ - t₀) * c) / (1 + 2 * (t₂ - t₀) * a) =
      (1 - 2 * (t₁ - t₀) * b) / (1 + 2 * (t₁ - t₀) * a) *
      ((1 - 2 * (t₂ - t₁) * c) / (1 + 2 * (t₂ - t₁) * b)) := by
  have h := (backward_concat_reflected h₀ h₀₁ h₁₂ h₂ hu h₀₁' h₁₂').2
  rw [ha, hb, hc, EReal.toReal_coe, EReal.toReal_coe] at h
  simpa only [mul_inv_rev, inv_ratio_finite] using congrArg (fun z : ℝ ↦ z⁻¹) h

/-- At the time-one endpoint, all three contact values can be finite while the denominator
of the long ratio in (4.34) vanishes. The upper semicontinuous terminal profile is finite
only at 2. The contacts at physical times `1/4, 1/2, 1` have positions `0, 0, 2`. -/
theorem exists_backwardHopfLaxArgmax_concat_infinite_ratio :
    ∃ u : ℝ → EReal, UpperSemicontinuous u ∧ (∀ x, u x ≤ ((1 / 2 : ℝ) : EReal)) ∧
      u 2 = 0 ∧ backwardHopfLax (1 / 2) u 0 = (-1 : ℝ) ∧
      backwardHopfLax (3 / 4) u 0 = (-2 / 3 : ℝ) ∧
      0 ∈ backwardHopfLaxArgmax (1 / 4) (backwardHopfLax (1 / 2) u) 0 ∧
      2 ∈ backwardHopfLaxArgmax (1 / 2) u 0 ∧ 2 ∈ backwardHopfLaxArgmax (3 / 4) u 0 ∧
      backwardHopfLaxRadialRatio (3 / 4) (backwardHopfLax (3 / 4) u 0).toReal (u 2) = ⊤ := by
  let u : ℝ → EReal := fun x ↦ if x = 2 then 0 else ⊥
  have hu : ∀ x, u x ≤ ((1 / 2 : ℝ) : EReal) := by
    intro x
    by_cases h : x = 2 <;> norm_num [u, h]
  have hsc : UpperSemicontinuous u := by
    intro x a ha
    by_cases hx : x = 2
    · have hzero : (0 : EReal) < a := by simpa [u, hx] using ha
      apply Filter.Eventually.of_forall
      intro y
      by_cases hy : y = 2
      · simpa [u, hy] using hzero
      · simpa [u, hy] using (bot_le.trans_lt hzero)
    · have hbot : (⊥ : EReal) < a := by simpa [u, hx] using ha
      have hopen : IsOpen ({2} : Set ℝ)ᶜ := isClosed_singleton.isOpen_compl
      filter_upwards [hopen.mem_nhds (show x ∈ ({2} : Set ℝ)ᶜ from hx)] with y hy
      simpa [u, show y ≠ 2 from hy] using hbot
  have hfar : Real.pi / 2 ≤ dist (0 : ℝ) 2 := by
    rw [Real.dist_eq]
    norm_num
    linarith only [Real.pi_lt_four]
  have hcap {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
      forwardHopfLax τ (-u) 0 = ((1 / (2 * τ) : ℝ) : EReal) := by
    apply (forwardHopfLax_eq_cap_iff hτ hτ' (neg_terminal_ge_half hu) 0).mpr
    intro y hy
    have hy' : y ≠ 2 := fun h ↦ by
      subst y
      exact (not_lt_of_ge hfar) (by simpa only [Metric.mem_ball, dist_comm (2 : ℝ) 0] using hy)
    simp [u, hy']
  have terminal : u 2 = ((0 : ℝ) : EReal) := by simp [u]
  have far_contact {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) : 2 ∈ backwardHopfLaxArgmax τ u 0 := by
    rw [backwardHopfLaxArgmax, mem_forwardHopfLaxArgmin_of_pos hτ, hcap hτ hτ',
      hopfLaxCos_of_far hfar, Pi.neg_apply, terminal, ← EReal.coe_neg,
      hopfLaxKernel_regular (by simp)]
    simp
  have hmid := hcap (τ := 1 / 2) (by norm_num) (by norm_num)
  have hlong := hcap (τ := 3 / 4) (by norm_num) (by norm_num)
  norm_num at hmid hlong
  have stage := congrFun (forwardHopfLax_between (s := 1 / 2) (t := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (-u) (neg_terminal_ge_half hu)) 0
  norm_num at stage
  have short : 0 ∈ backwardHopfLaxArgmax (1 / 4) (backwardHopfLax (1 / 2) u) 0 := by
    rw [backwardHopfLaxArgmax, neg_backwardHopfLax, mem_forwardHopfLaxArgmin_of_pos (by norm_num),
      ← stage, hmid, hlong, dist_self, hopfLaxCos_zero]
    rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl,
      hopfLaxKernel_one_regular (by norm_num) (by norm_num)]
    norm_num
  have middle : backwardHopfLax (1 / 2) u 0 = (-1 : ℝ) := by
    rw [backwardHopfLax, hmid]
    norm_num
  have early : backwardHopfLax (3 / 4) u 0 = (-2 / 3 : ℝ) := by
    rw [backwardHopfLax, hlong, ← EReal.coe_neg]
    congr 1
    ring
  refine ⟨u, hsc, hu, terminal, middle, early, short, far_contact (by norm_num) (by norm_num),
    far_contact (by norm_num) (by norm_num), ?_⟩
  rw [early, EReal.toReal_coe, terminal, backwardHopfLaxRadialRatio_coe (by norm_num)]
  norm_num

end EVIPaper
